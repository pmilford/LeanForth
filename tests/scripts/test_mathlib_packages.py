#!/usr/bin/env python3
"""docs/user/mathlib-packages.json, the list of packages for `bin/leanforth build --packages`, against its schema and, where
MATHLIB names a checkout of the pinned Mathlib with its packages, against their Lake files: names, roots, options, folders."""
import importlib.util, json, os, pathlib, re, sys, unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tests" / "support"))
import schema_subset  # noqa: E402
spec = importlib.util.spec_from_file_location("mathlib_survey", ROOT / "scripts/mathlib-survey.py")
survey = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = survey
spec.loader.exec_module(survey)

LIST = json.loads((ROOT / "docs/user/mathlib-packages.json").read_text())
OWN = [package for package in LIST["packages"] if "name" not in package]   # Lean's: not of a Lake file that is shipped
OTHERS = [package for package in LIST["packages"] if "name" in package]
CORE = ["interpreter.prefer_native=false", "pp.rawOnError=true", "internal.parseQuotWithCurrentStage=true", "linter.coreInternal=true"]


def texts(options, above=""):
    """NAME=VALUE for a table of options in a lakefile.toml."""
    return [text for name, value in options.items() for text in (texts(value, f"{above}{name}.") if isinstance(value, dict)
                                                                 else [f"{above}{name}={json.dumps(value)}"])]


def toml_package(folder, root):
    """(name, options) of the library with that root."""
    data = survey.lakefile_of(folder)
    library = next(lib for lib in data["lean_lib"] if lib["name"] == root)
    refused = {"moreLeanArgs", "weakLeanArgs", "srcDir", "plugins"} & {*data, *library} | ({"precompileModules"} & {k for k, v in data.items() if v is True})
    assert not refused, f"{folder}: {refused}"
    return data["name"], texts(data.get("leanOptions", {})) + texts(library.get("leanOptions", {}))


def lean_options(text, name):
    block = re.search(rf"abbrev {name}\b[^=]*:=\s*#\[(.*?)\n\s*\]", text, re.S)[1]
    lines = "\n".join(line.split("--")[0] for line in block.splitlines())
    return [f"{option}={value}" for option, value in re.findall(r"⟨`([\w.]+),\s*(?:\.ofNat\s+)?(\w+)⟩", lines)]


class Packages(unittest.TestCase):
    def test_the_schema(self):
        validator = schema_subset.Validator(json.loads((ROOT / "schemas/packages-0.1.schema.json").read_text()))
        self.assertEqual(validator.errors(LIST), [])
        for wrong in ({"packages": []}, {"more": 1}, {"packages": [{"roots": ["A.B"], "folder": "x"}]}, {"packages": [{"roots": ["A"]}]},
                      {"packages": [{"roots": ["A"], "folder": "x", "options": ["=b"]}]}, {"workspace": ""}):
            self.assertTrue(validator.errors(LIST | wrong), wrong)

    def test_leans_own_libraries_have_the_options_of_its_build(self):
        self.assertEqual([package["roots"] for package in OWN], [["Init", "Std", "Lean"], ["Lake"]])
        self.assertTrue(all(package["options"] == CORE for package in OWN))

    @unittest.skipUnless(os.environ.get("MATHLIB"), "NOT RUN: MATHLIB names no checkout of Mathlib")
    def test_the_lake_files(self):
        mathlib = pathlib.Path(os.environ["MATHLIB"])
        manifest = json.loads((mathlib / "lake-manifest.json").read_text())
        self.assertEqual({package["name"] for package in OTHERS}, {package["name"] for package in manifest["packages"]} - {"Cli"} | {"mathlib"})
        for package in OTHERS:
            with self.subTest(package["name"]):
                folder, (root,) = mathlib / package["folder"], package["roots"]
                self.assertTrue((folder / f"{root}.lean").is_file())
                if (folder / "lakefile.toml").is_file():
                    name, options = toml_package(folder, root)
                else:
                    text = (folder / "lakefile.lean").read_text()
                    name = re.search(r"^package (\S+)", text, re.M)[1]
                    options = lean_options(text, "mathlibLeanOptions") + [f"weak.{option}" for option in lean_options(text, "mathlibOnlyLinters")] \
                        if root == "Mathlib" else []
                    self.assertEqual("leanOptions" in text, root == "Mathlib")
                self.assertEqual((name, options), (package["name"], package.get("options", [])))


if __name__ == "__main__":
    unittest.main()
