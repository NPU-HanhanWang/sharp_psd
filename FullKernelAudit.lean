import PaperAudit
import Audit11.Research
import Audit11.Cube.CubeSpectralCounts
import Audit11.Cube.CubeWalshSpectrum
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

open Lean Elab Command

private def projectModule (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  let mod ← env.allImportedModuleNames[idx.toNat]?
  if (`Paper).isPrefixOf mod || (`SDPFormal).isPrefixOf mod || (`Audit11).isPrefixOf mod ||
      mod == `Verify11 then
    some mod
  else
    none

private def kind (info : ConstantInfo) : String :=
  match info with
  | .axiomInfo _ => "axiom"
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | _ => "generated"

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let declarations := env.constants.fold (init := #[]) fun acc name info =>
    match projectModule env name with
    | some mod => acc.push (mod, name, info)
    | none => acc
  if declarations.isEmpty then
    throwError "No project declarations found"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for (mod, name, info) in declarations.qsort (fun a b => a.2.1.toString < b.2.1.toString) do
    let axioms ← collectAxioms name
    let dependencies := info.getUsedConstantsAsSet.toArray.filter
      (fun dep => (projectModule env dep).isSome)
    let deps := String.intercalate "," (dependencies.toList.map Name.toString |>.mergeSort)
    let ax := String.intercalate "," (axioms.toList.map Name.toString |>.mergeSort)
    logInfo m!"AUDIT|{mod}|{kind info}|{name}|{ax}|{deps}"
    if kind info == "axiom" || axioms.any (fun axiomName => !allowed.contains axiomName) then
      logError m!"Unexpected axiom dependency for {name}: {axioms}"
  logInfo m!"AUDIT COUNT {declarations.size}"
