
-- The learner's syntax is checked before macro expansion. Private
-- implementation tactics used by an approved brick are not student moves.
@[expose] public meta section
namespace AlgebraTeaching
open Lean

def atomText (s : Syntax) : String :=
  match s with
  | .atom _ val => val.trimAscii.toString
  | _ => ""

def seqKind (s : Syntax) : Bool := s.isOfKind `Lean.Parser.Tactic.tacticSeq

def grouping (s : Syntax) : Bool :=
  s.isOfKind `Lean.cdot || s.isOfKind `Lean.Parser.Tactic.paren ||
  s.isOfKind `Lean.Parser.Tactic.case || s.isOfKind `Lean.Parser.Tactic.case'

def ruleError (s : Syntax) (name : String) (ops : List String) : MacroM Unit :=
  Macro.throwErrorAt s ("本关请使用 / Available tactics: " ++ String.intercalate ", " ops ++
    ".  此处不可用 / Unavailable here: " ++ name)

partial def checked (s : Syntax) (ops : List String) (goal : TSyntax `term)
    (outer := false) (witnessFirst := false) : MacroM Syntax := do
  if !seqKind s then
    if s.getArgs.isEmpty then return s
    return s.setArgs (← s.getArgs.mapM fun child => checked child ops goal)
  let form := s[0]
  let slot := if form.isOfKind `Lean.Parser.Tactic.tacticSeq1Indented then 0 else 1
  let list := form[slot]
  let mut children := #[]
  for i in [:list.getNumArgs] do
    let item := list[i]
    if i % 2 != 0 then
      children := children.push item
      continue
    let op := atomText item[0]
    if outer && i+1 == list.getNumArgs && op == "done" then
      children := children.push item
      continue
    if outer && witnessFirst && i == 0 && op != "use" && op != "skip" then
      Macro.throwErrorAt item "请先用 use 填写你选择的见证。 / First give your chosen witness with use."
    if !grouping item then
      let permitted := ops.contains op || (op == "rewrite" && ops.contains "rw")
      if !permitted then ruleError item (if op.isEmpty then toString item.getKind else op) ops
      if op == "simp" || op == "simpa" then
        let onlyFlag := if op == "simpa" then item[3][2] else item[3]
        unless onlyFlag.getArgs.any (fun a => atomText a == "only") do
          Macro.throwErrorAt item "请用 only 明确选择化简规则。 / Name your simplification rules with only."
      if op == "decide" then
        -- decide may check a selected finite case. It cannot choose an
        -- existential witness, nor replace the whole exercise at its start.
        let notWitness ← withRef item `(tactic| fail_if_success (apply Exists.intro))
        let notOpening ← withRef item `(tactic| fail_if_success (guard_target = $goal))
        children := children ++ #[notWitness.raw, mkNullNode, notOpening.raw, mkNullNode, item]
        continue
    children := children.push (← checked item ops goal)
  return s.setArg 0 (form.setArg slot (list.setArgs children))

macro "aa_proof " allowed:str original:term:max firstWitness:num inner:tactic : tactic => do
  let ops := allowed.getString.splitOn " "
  let mut args := inner.raw.getArgs
  let some i := args.findIdx? seqKind | Macro.throwError "missing proof body"
  args := args.set! i (← checked args[i]! ops original true (firstWitness.getNat != 0))
  return ⟨inner.raw.setArgs args⟩
end AlgebraTeaching
end
