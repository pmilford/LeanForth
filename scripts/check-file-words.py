#!/usr/bin/env python3
"""Fail when a word by which Lean code reaches files or the process has no row in docs/development/FILE_WORDS.md.

Usage: python3 scripts/check-file-words.py [ROOT] [--list]

A file's code can act on the disk, or learn something of it, by the runtime's public words alone (word list lf-rt:
Lean's C name without lean_, - for _). `leanforth build` records what a file's code learned, and believes an earlier
result only when that is still so; a word that nobody thought of there makes a wrong module "accepted" from a record.
So the words are not listed from memory: this script follows the calls, from each public word that src/rt and
src/bridge define, through src/lib and what IS puts into a DEFER, down to the host's words for files, processes, the clock and the environment
(HOST; the texts of a panic are not followed), and adds the operations that the runtime refuses (io.fs, missing-ops).

Each such word needs a row, with every cell filled; a row for a word that is no longer one fails too. The test files
and the planted faults that a row names must exist, or its cell says `none:` and why. --list prints the words.
"""
import collections
import importlib.util
import pathlib
import re
import sys
import tomllib

HERE = pathlib.Path(__file__).resolve().parent
TABLE = "docs/development/FILE_WORDS.md"
HOST = set("""open-file create-file delete-file rename-file file-status file-size resize-file read-file read-line
write-file write-line flush-file reposition-file close-file open-dir read-dir close-dir make-directory =mkdir
mkdir-parents set-dir get-dir slurp-file slurp-fid included required system sh-get open-pipe getenv setenv utime ntime
time&date bye (bye) open-lib lib-sym open-path-file getpid system-call fork() (fork)""".split())
PANICS = {"out-of-memory", "internal-panic", "internal-panic-unreachable", "panic-fn", "panic-text", "panic-said", "err-type"}
REFUSED = re.compile(r's"\s(io-[a-z-]+)"\s+text,\s+s"\s\d"\s+text,')


def reader():
    spec = importlib.util.spec_from_file_location("check_duplicates", HERE / "check-duplicates.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.tokens


def definitions(path, tokens):
    """(name, words of the body, word list that it goes into) of the colon definitions, the tables and each IS of a file."""
    found, into = [], None
    toks = [token for token, _ in tokens(path.read_text(encoding="utf-8"))]
    for i, token in enumerate(toks):
        if token == "set-current" and i:
            into = toks[i - 1]
        elif token == "rt-open":
            into = "lf-rt-private"
        elif token in (":", "create") and i + 1 < len(toks):
            ends = (";",) if token == ":" else (":", "create", "constant", "variable", "value", "defer", "set-current")
            end = next((j for j in range(i + 2, len(toks)) if toks[j] in ends), len(toks))
            found.append((toks[i + 1], set(toks[i + 2:end]), into))
        elif token == "is" and 1 < i < len(toks) - 1:
            found.append((toks[i + 1], given_to_is(toks, i), None))
    return found


def given_to_is(toks, i):
    """What the DEFER behind the IS at I does then: the word before it, or the body of the :NONAME that ends there."""
    begin = next((j for j in range(i, -1, -1) if toks[j] == ":noname"), i - 1) if toks[i - 1] == ";" else i - 1
    return set(toks[begin:i])


def file_words(root):
    """{public word: the host's words that it reaches}, those that reach none left out."""
    tokens, nodes, named = reader(), [], collections.defaultdict(list)
    for folder in ("lib", "rt", "bridge"):
        for path in sorted((root / "src" / folder).glob("*.fs")):
            for name, body, into in definitions(path, tokens):
                named[name].append(len(nodes))
                nodes.append((name, path, body - PANICS, into))

    def callees(word, path):
        """The file's own definitions of that name, else those of the lower layers, else all."""
        all_of = named.get(word, [])
        own = [k for k in all_of if nodes[k][1] == path]
        return own or [k for k in all_of if nodes[k][1].parent.name in ("lib", "rt")] or all_of

    def host(word, path):
        """The host's word of that name: the file has none of its own (process.fs's system-call is the system)."""
        return word in HOST and (word == "system-call" or path not in {nodes[k][1] for k in named.get(word, [])})
    reached = [{word for word in body if host(word, path)} for _, path, body, _ in nodes]
    users = collections.defaultdict(set)
    for k, (_, path, body, _) in enumerate(nodes):
        for word in body - reached[k]:
            for callee in callees(word, path):
                users[callee].add(k)
    todo = [k for k in range(len(nodes)) if reached[k]]
    while todo:
        k = todo.pop()
        for user in users[k]:
            if not reached[k] <= reached[user]:
                reached[user] |= reached[k]
                todo.append(user)
    out = collections.defaultdict(set)
    for k, (name, path, _, into) in enumerate(nodes):
        if reached[k] and into == "lf-rt" and path.parent.name != "lib" and name not in PANICS:
            out[name] |= reached[k]
    for name in REFUSED.findall((root / "src/rt/io.fs").read_text(encoding="utf-8")):
        out.setdefault(name, {"refused"})
    return dict(out)


def fault_ids(root):
    files = [root / "tests/mutants/faults.toml", *(root / "tests/mutants/faults.d").glob("*.toml")]
    return {fault["id"] for file in files if file.exists() for fault in tomllib.loads(file.read_text(encoding="utf-8")).get("fault", [])}


def rows(text):
    """The cells of each row of the document's tables whose first cell names words in backticks."""
    for line in text.splitlines():
        if line.startswith("| `"):
            yield [cell.strip() for cell in re.split(r"(?<!\\)\|", line)[1:-1]]


def problems(root):
    words, faults, seen, out = file_words(root), fault_ids(root), set(), []
    for cells in rows((root / TABLE).read_text(encoding="utf-8")):
        names = re.findall(r"`([^`]+)`", cells[0])
        if len(cells) != 6 or not all(cells):
            out.append(f"{names[0]}: a row has six cells, none of them empty")
            continue
        for name in names:
            if name in seen:
                out.append(f"{name}: has two rows")
            if name not in words:
                out.append(f"{name}: reaches neither files nor the process any more, or is not public: take it out of its row")
            seen.add(name)
        for test in re.findall(r"`([^`]+)`", cells[4]):
            if "/" in test and not (root / test).exists():
                out.append(f"{names[0]}: there is no test file {test}")
        for fault in re.findall(r"`([^`]+)`", cells[5]):
            if fault not in faults:
                out.append(f"{names[0]}: there is no planted fault {fault}")
        for cell in cells[4:]:
            if "`" not in cell and not re.match(r"none: .", cell):
                out.append(f"{names[0]}: name a test and a fault, or say `none:` and why")
    out += [f"{name}: Lean code can reach {', '.join(sorted(words[name]))} by it, and it has no row in {TABLE}"
            for name in sorted(set(words) - seen)]
    return out


def main():
    given = [a for a in sys.argv[1:] if not a.startswith("--")]
    root = pathlib.Path(given[0]) if given else HERE.parent
    if "--list" in sys.argv:
        for name, hosts in sorted(file_words(root).items()):
            print(name, *sorted(hosts))
        return 0
    found = problems(root)
    for line in found:
        print(f"file words: {line}")
    print(f"file words: {len(file_words(root))} words, each with a row" if not found else f"file words: {len(found)} problems")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())
