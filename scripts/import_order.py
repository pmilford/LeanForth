"""The source files of a Lean library in the order of their imports.

    import import_order
    import_order.in_order({"A/B.lean": its text without comments, ...})   # -> the paths

A file comes after all that it imports of the others, and as soon as one that needs it: depth first, from the
paths in their order. So one who goes through the list meets each part of the library when it is first needed,
and what the files so far rest on grows with them.
"""
import re

# One line of a file's header: `module`, `prelude` or an import (in group 1 what is imported).
HEADER = re.compile(r"\s*(?:module\b|prelude\b|(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+))")


def imports(text):
    """The names that the header of a file imports, in order; text is without comments."""
    found, at = [], 0
    while line := HEADER.match(text, at):
        at = line.end()
        if line[1]:
            found.append(line[1].replace("«", "").replace("»", ""))
    return found


def in_order(texts):
    needs = {path: [other for name in imports(text) if (other := name.replace(".", "/") + ".lean") in texts]
             for path, text in texts.items()}
    order, seen = [], set()
    for first in sorted(texts):
        waiting = [(first, False)]
        while waiting:
            path, done = waiting.pop()
            if done:
                order.append(path)
            elif path not in seen:
                seen.add(path)
                waiting += [(path, True), *((other, False) for other in reversed(needs[path]))]
    return order
