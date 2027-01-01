#!/usr/bin/env python3
"""Which files of a worktree a command opened: scripts/tested-tree.py keeps the list with a recorded pass, so that
the pass counts until one of them changes (TESTING_STRATEGY.md, "What a pass read").

  python3 scripts/reads.py [--tree DIR] -- COMMAND ARG...     runs it and prints what it opened

Linux tells it (inotify, no privilege and no cost to the command): every folder of the worktree is watched, and each
opening of a file or a folder in it is an event, whichever process does it, also through a bind mount and also when a
program is started. The events name no process: only one command may run in the worktree at a time, else its list
holds the other's files too (more is listed then, never less).

What it cannot see makes the answer unknown (known is False, why says it), never shorter:
  - a queue that ran over;
  - a file that was there before the run and that git does not track (build/...): what it was made from is not in the
    list. Python's own compiled files are the exception: __pycache__/NAME.cpython-312.pyc stands for NAME.py;
  - the watch could not be set up, a watched folder with tracked files was taken away, or an opening made by the
    watch itself at the end was not told.
It does not see that a program asked whether a file is there, or for its size, without opening it, nor a second name (hard link) made for it, nor what is read outside the
worktree or through git: scripts/tested-tree.py has rules for these."""
import argparse
import ctypes
import os
import re
import select
import struct
import subprocess
import sys
import threading

IN_MOVED_FROM = 0x40   # a file's name taken away: as if opened, it may be read under the other
IN_OPEN, IN_DELETE_SELF, IN_MOVE_SELF, IN_Q_OVERFLOW, IN_ISDIR = 0x20, 0x400, 0x800, 0x4000, 0x40000000
IN_ONLYDIR, IN_CLOEXEC, IN_NONBLOCK = 0x01000000, 0o2000000, 0o4000
EVENT = struct.Struct("iIII")
LEFT_OUT = {".git", ".tools", ".claude/work", ".claude/worktrees"}   # not of the tree: data beside it
COMPILED = re.compile(r"^(?:(.*)/)?__pycache__/([^/]+?)\.[\w-]+(?:\.opt-\d)?\.pyc(?:\.\d+)?$")


def tracked(tree):
    """The paths git tracks in TREE."""
    run = subprocess.run(["git", "-C", tree, "ls-files", "-z"], capture_output=True, check=True)
    return {os.fsdecode(p) for p in run.stdout.split(b"\0") if p}


def folders_and_files(tree):
    """(every folder of TREE but LEFT_OUT, every file in them), relative to it; "" is TREE itself."""
    folders, files = [], set()
    for top, names, plain in os.walk(tree):
        here = os.path.relpath(top, tree)
        here = "" if here == "." else here
        names[:] = [n for n in names if os.path.join(here, n) not in LEFT_OUT]
        folders.append(here)
        files.update(os.path.join(here, n) for n in plain)
    return folders, files


class Watch:
    """with Watch(TREE) as seen: ...run...   then seen.files, seen.folders (tracked files and folders opened),
    seen.known and seen.why."""

    def __init__(self, tree):
        self.tree, self.known, self.why = os.path.abspath(tree), True, []
        self.files, self.folders = set(), set()
        self.raw, self.at, self.fd, self.thread = set(), {}, -1, None
        self.over = os.pipe()

    def unknown(self, why):
        self.known = False
        if why not in self.why:
            self.why.append(why)

    def __enter__(self):
        try:
            self.names = tracked(self.tree)
            folders, self.before = folders_and_files(self.tree)
            libc = ctypes.CDLL(None, use_errno=True)
            self.fd = libc.inotify_init1(IN_CLOEXEC | IN_NONBLOCK)
            if self.fd < 0:
                raise OSError(ctypes.get_errno(), "inotify_init1")
            for folder in folders:
                watch = libc.inotify_add_watch(self.fd, os.fsencode(os.path.join(self.tree, folder)),
                                               IN_OPEN | IN_MOVED_FROM | IN_DELETE_SELF | IN_MOVE_SELF | IN_ONLYDIR)
                if watch < 0:
                    raise OSError(ctypes.get_errno(), f"inotify_add_watch {folder}")
                self.at[watch] = folder
            self.thread = threading.Thread(target=self.listen, daemon=True)
            self.thread.start()
        except (OSError, subprocess.CalledProcessError) as error:
            self.unknown(f"the worktree could not be watched: {error}")
        return self

    def listen(self):
        """Take events until __exit__ writes to the pipe, then those still in the queue."""
        while True:
            ready = select.select([self.fd, self.over[0]], [], [])[0]
            if not self.take() and self.over[0] in ready:
                return

    def take(self):
        """Whether there were events."""
        try:
            data = os.read(self.fd, 1 << 18)
        except BlockingIOError:
            return False
        at = 0
        while at < len(data):
            watch, mask, _, length = EVENT.unpack_from(data, at)
            name = data[at + EVENT.size:at + EVENT.size + length].rstrip(b"\0")
            at += EVENT.size + length
            if mask & IN_Q_OVERFLOW:
                self.unknown("more files were opened at once than Linux keeps events for")
            elif mask & (IN_DELETE_SELF | IN_MOVE_SELF):
                if any(n.startswith(self.at[watch] + "/") for n in self.names):
                    self.unknown(f"the folder {self.at[watch]} was taken away or moved")
            elif mask & IN_ISDIR and not mask & IN_OPEN:
                pass   # a folder with tracked files that goes away tells it itself
            elif mask & (IN_OPEN | IN_MOVED_FROM) and watch in self.at:
                self.raw.add((self.at[watch], os.fsdecode(name), bool(mask & IN_ISDIR)))
        return bool(data)

    def __exit__(self, *_):
        os.write(self.over[1], b".")
        if self.thread:
            self.thread.join()
            self.still_told()
        for fd in (self.fd, *self.over):
            if fd >= 0:
                os.close(fd)
        self.sort_out()

    def still_told(self):
        """Open one tracked file and ask for the event: a watch that has gone deaf must not give a short list."""
        name = min(self.names, default="")
        found, self.raw = self.raw, set()
        try:
            with open(os.path.join(self.tree, name), "rb"):
                pass
            self.take()
        except OSError:
            pass
        if (os.path.dirname(name), os.path.basename(name), False) not in self.raw:
            self.unknown("the watch did not tell of a file opened at the end")
        self.raw = found

    def sort_out(self):
        for folder, name, is_folder in self.raw:
            path = os.path.join(folder, name) if name else folder
            if is_folder:
                self.folders.add(path)
                continue
            made = COMPILED.match(path)
            if made:
                path = os.path.join(made[1] or "", made[2] + ".py")
            if path in self.names:
                self.files.add(path)
            elif path in self.before and path not in LEFT_OUT:   # (.git is a file in a worktree)
                self.unknown(f"it opened {path}, which was there before and which git does not track")
        self.folders = {f for f in self.folders if f not in LEFT_OUT and "__pycache__" not in f}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--tree", default=".")
    parser.add_argument("command", nargs="+")
    args = parser.parse_args()
    with Watch(args.tree) as seen:
        status = subprocess.run(args.command, cwd=args.tree).returncode
    for path in sorted(seen.files):
        print(path)
    print(f"reads: {len(seen.files)} tracked files opened, folders: {' '.join(sorted(seen.folders)) or 'none'}; "
          + ("complete" if seen.known else "NOT KNOWN: " + "; ".join(seen.why)), file=sys.stderr)
    return status


if __name__ == "__main__":
    sys.exit(main())
