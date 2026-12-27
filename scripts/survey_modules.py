"""--write-modules of scripts/mathlib-survey.py: `elab` writes the module file of every file that it accepts
(-o, docs/user/ELAB.md), and its parts are compared byte for byte with those of the library's own build.

They go to OUT/VERSION/modules, by the module's name, and stay there; no run imports one of them. What became
of a file's is in its record ("module") and counted in the report. No verdict rests on it: a file whose bytes
differ is as equal as its constants are. The first difference is named by scripts/olean-diff.py.
"""
import json
import pathlib
import subprocess
import sys

TOOL = pathlib.Path(__file__).with_name("olean-diff.py")
ENDS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")
SHOWN = 20


class Modules:
    """Where a survey's module files go, and what they are compared with."""
    def __init__(self, folder, built, package):
        self.folder, self.built, self.package = folder, built, package

    def file(self, path):
        return self.folder / (path[:-len(".lean")] + ".olean")

    def options(self, output):
        """elab's: output is a file's module file, or the folder of them all with --all."""
        output.parent.mkdir(parents=True, exist_ok=True)
        return ["-o", str(output), "--package", self.package]

    def became(self, path, lines):
        """What the report's lines and the files themselves say of path's module file."""
        told = [line for line in lines if isinstance(line, dict) and "moduleFile" in line]
        if not told or told[-1].get("written") is not True:
            return {"written": False, "reason": told[-1].get("reason") if told else "the run ended without a word of it"}
        ours, leans = self.parts(self.file(path)), self.parts(self.built / (path[:-len(".lean")] + ".olean"))
        other = [end for end in ENDS if ours.get(end) != leans.get(end)]
        return {"written": True, "bytes": sum(map(len, ours.values())), "other": other,
                **({"first": self.first(path)} if other else {})}

    @staticmethod
    def parts(olean):
        files = {end: olean.with_suffix(end) for end in ENDS}
        return {end: file.read_bytes() for end, file in files.items() if file.is_file()}

    def first(self, path):
        """The first difference, in olean-diff.py's words."""
        built = self.built / (path[:-len(".lean")] + ".olean")
        run = subprocess.run([sys.executable, str(TOOL), str(self.file(path)), str(built)], capture_output=True, text=True)
        lines = [line.strip() for line in (run.stdout + run.stderr).splitlines() if "the same bytes" not in line]
        return " ".join(lines[:4])[:400]


def figures(records):
    """The report's data over records with a "module"."""
    found = [(r["file"], r["module"]) for r in records if r.get("module")]
    written = [(file, m) for file, m in found if m["written"]]
    return {"written": len(written), "same": sum(not m["other"] for _, m in written),
            "bytes": sum(m["bytes"] for _, m in written),
            "other": [{"file": file, "parts": m["other"], "first": m["first"]} for file, m in written if m["other"]],
            "notWritten": [{"file": file, "reason": m["reason"]} for file, m in found if not m["written"]]}


def said(data):
    """The report's lines."""
    lines = ["", f"module files written: {data['written']} ({data['bytes'] / 1e6:.1f} MB); every byte as in the "
             f"library's own build: {data['same']}; not written: {len(data['notWritten'])}"]
    for other in data["other"][:SHOWN]:
        lines.append(f"  other bytes: {other['file']} ({', '.join(other['parts'])}): {other['first']}")
    return lines + [f"  not written: {n['file']}: {n['reason']}" for n in data["notWritten"][:SHOWN]]
