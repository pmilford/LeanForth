import Lean
/-! Prints the forms of Lean that have no descriptor and that a LeanForth text can say by their sign:
those that stand behind a term, and all steps (of `conv` too). tests/text/undescribed.txt has them with
their signs; tests/elab/elab_text.py compares the two. With Mathlib imported the list is the same. -/
open Lean Parser
run_cmd do
  let env ← getEnv
  let state := parserExtension.getState env
  for category in [`term, `tactic, `conv] do
    let some found := state.categories.find? category | continue
    let mut names : Array String := #[]
    for (kind, _) in found.kinds.toList do
      let some info := env.find? kind | continue
      if info.type.isConstOf ``ParserDescr || info.type.isConstOf ``TrailingParserDescr then continue
      if category == `term && !info.type.isConstOf ``TrailingParser then continue
      names := names.push s!"{category} {kind}"
    for name in names.qsort (· < ·) do IO.println name
