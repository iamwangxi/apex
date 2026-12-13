import Topo
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr

/-! Full project declaration audit, including private and generated constants. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner == "Statements" || owner == "Topo" || owner.startsWith "Topo." then
        names := names.push name
  names := names.qsort Name.quickLt
  for name in names do
    let info ← getConstInfo name
    let idx := (env.getModuleIdxFor? name).get!
    let owner := env.header.moduleNames[idx.toNat]!.toString
    let kind := match info with
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .inductInfo _ => "inductive"
      | .quotInfo _ => "quotient"
    if kind == "axiom" || kind == "opaque" || info.isUnsafe then
      throwError "Forbidden project declaration: {name}: {kind}"
    if (Compiler.getImplementedBy? env name).isSome || (getExternAttrData? env name).isSome then
      throwError "Forbidden implementation attribute: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unapproved project axiom dependency: {name}: {ax}"
    let record := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner),
      ("kind", toJson kind), ("internal", toJson name.isInternal),
      ("axioms", toJson (axioms.toList.map Name.toString)),
      ("unsafe", toJson false), ("implemented_by", toJson false), ("extern", toJson false)]
    logInfo s!"CCREL_ALL_DECL {record.compress}"
  logInfo s!"CCREL_ALL_COUNT {names.size}"
