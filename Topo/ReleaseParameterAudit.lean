import Topo.CurveComplexContractibilityStandard
import Topo.CurveComplexContractibilityStandard
open Lean Elab Command Meta in
run_cmd do
  for (name, expected) in [
    (``Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard, #["c1", "c1r", "c3", "c2a", "c2b", "c4i", "c4ls", "c4m", "hS", "hB", "c5e", "c5g", "c5c", "c5s"]),
    (``Topo.CurveComplexContractibility.genus_two_contractible, #["c1", "c1r", "c3", "c2a", "c2b", "c4i", "c4ls", "c4m", "hS", "hB", "c5e", "c5g", "c5c", "c5s", "hHcone", "hHL", "hMC", "hCC", "hBH", "hDCC", "hOCC", "hE", "hTC", "hSquare", "hPower", "hHatcher", "curveG", "curveP", "curveC", "curveA", "curveT", "curveI", "curveB", "curveE", "diskJ", "boundary", "interiorG", "interiorB", "annulusC", "disjointA", "interiorE", "parallel", "curveS"])] do
    let info ← getConstInfo name
    let actual ← liftTermElabM do
      forallTelescope info.type fun args _ => do
        let mut names := #[]
        for arg in args do
          let decl ← arg.fvarId!.getDecl
          unless decl.binderInfo == .default do
            throwError "Non-explicit main input: {decl.userName}"
          names := names.push decl.userName.toString
        pure names
    unless actual == expected do
      throwError "Main parameter list changed: {name}: {actual}"
    let record := Json.mkObj [("name", toJson name.toString), ("parameters", toJson actual.toList)]
    logInfo s!"CCREL_PARAMETERS {record.compress}"

open Lean Elab Command in
run_cmd do
  for n in #[`Topo.CurveComplexContractibility.genus_two_contractible,
      `Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard] do
    let ci ← getConstInfo n
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof: {n}"
    let mut ty := ci.type
    let mut body := value
    let mut count : Nat := 0
    while let .forallE p _ rest bi := ty do
      unless bi == .default do throwError "Non-explicit strengthened input: {p}"
      let .lam q _ tail _ := body | throwError "Missing proof binder: {p}"
      unless q == p && tail.hasLooseBVar 0 do
        throwError "Unused strengthened input: {n}: {p}"
      ty := rest
      body := tail
      count := count + 1
    logInfo m!"CCREL_USED {n}: {count} individually used explicit inputs"
  let flat ← getConstInfo `Topo.OpenEdgeFlatness.openEdgeLocalFlatness
  unless flat.type == .const `Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem [] do
    throwError "C1e proof has additional premises"
  logInfo "CCREL_PROVED C1e: zero premises"
