#!/usr/bin/env python3
"""For gforth-native.sh: python3 tests/support/native_line.py TEST.fs prints LINE FILE, the place after
which the words of src/ get machine code: the test's last line that loads a file of src/, itself or through
a support file, but none after the first context-new, from which on none can be made. LINE 0: no such line.
When that line loads a whole test, which ends the process (bye), the place is in that one."""
import os
import re
import sys

LOAD = re.compile(r"(?:^|\s)(?:require|include)\s+(\S+)")
COMMENT = re.compile(r"\s*\\(\s|$)")
BYE = re.compile(r"(^|\s)bye(\s|$)")


def code_lines(path):
    """(number, line) of the lines of PATH that are no comment."""
    with open(path, encoding="utf-8", errors="replace") as text:
        return [(n, line) for n, line in enumerate(text, 1) if not COMMENT.match(line)]


def reaches_source(path, seen):
    """Whether the file at PATH is one of src/ or loads one."""
    path = os.path.normpath(path)
    if "src" in path.split(os.sep):
        return True
    if path in seen or not os.path.isfile(path):
        return False
    seen.add(path)
    return any(reaches_source(name, seen) for _, line in code_lines(path) for name in loads(path, line))


def loads(path, line):
    """The files that LINE of PATH loads; ~+/ is the working directory, as in Gforth."""
    return [name[3:] if name.startswith("~+/") else os.path.join(os.path.dirname(path), name)
            for name in LOAD.findall(line)]


def native_place(path):
    last, loaded = 0, ""
    for number, line in code_lines(path):
        if "context-new" in line:
            break
        names = loads(path, line)
        if any(reaches_source(name, set()) for name in names):
            if len(names) > 1:
                sys.exit(f"{path}:{number}: two loads in a line: the second would stay threaded")
            last, loaded = number, os.path.normpath(names[0])
    if last and not loaded.startswith("src" + os.sep) and any(BYE.search(line) for _, line in code_lines(loaded)):
        return native_place(loaded)
    return last, path


if __name__ == "__main__":
    print(*native_place(sys.argv[1]))
