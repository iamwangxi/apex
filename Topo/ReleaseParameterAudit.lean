import Topo.DependencyAudit
import Topo.CappedTorusBridgeSingle
import Topo.CurveComplexMain
import Topo.CurveComplexMain
open Lean Elab Command Meta in
run_cmd do
  for (name, expected) in [
    (``Topo.CurveComplexMain.strongDeformationRetraction_X, #["c1", "c1r", "c3", "c2a", "c2b", "c4i", "c4ls", "c4m", "hS", "hB", "c5e", "c5g", "c5c", "properArc"]),
    (``Topo.CurveComplexMain.genus_two_contractible, #["c1", "c1r", "c3", "c2a", "c2b", "c4i", "c4ls", "c4m", "hS", "hB", "c5e", "c5g", "c5c", "properArc", "hm", "hHcone", "hMC", "hCC", "hBH", "hDCC", "hOCC", "hE", "hTC", "hSquare", "hPower", "curveG", "curveP", "curveC", "curveT", "curveI", "curveB", "curveE", "interiorG", "interiorB", "annulusC", "disjointA", "interiorE", "parallel", "closedBaer", "closedSlopes"])] do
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
  for n in #[`Topo.CurveComplexClassical.genus_two_contractible, `Topo.CurveComplexMain.genus_two_contractible,
      `Topo.CurveComplexMain.strongDeformationRetraction_X,
      `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus,
      `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single,
      `Topo.CurveComplexContractibility.genus_two_contractible,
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

open Lean Elab Command Meta in
run_cmd do
  let names := #[`Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus,
    `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single,
    `Topo.CurveComplexContractibility.genus_two_contractible]
  let expectedLast := #[#[`closedBaer, `closedSlopes], #[`closedSlopesH], #[`curveS]]
  let main ← getConstInfo names[0]!
  for i in [0:names.size] do
    let ci ← getConstInfo names[i]!
    let mut left := main.type
    let mut right := ci.type
    for _ in [0:42] do
      let .forallE p pt pr pb := left | throwError "Missing main common input"
      let .forallE q qt qr qb := right | throwError "Missing alternative common input"
      unless p == q && pt == qt && pb == qb do
        throwError "First-42 binder mismatch: {names[i]!}: {p}"
      left := pr
      right := qr
    let mut last := #[]
    while let .forallE p _ rest bi := right do
      unless bi == .default do throwError "Non-explicit alternative input"
      last := last.push p
      right := rest
    unless last == expectedLast[i]! do throwError "Alternative input list mismatch"
    let mut conclusion := main.type
    while let .forallE _ _ rest _ := conclusion do conclusion := rest
    unless right == conclusion do throwError "Alternative conclusion mismatch"
  logInfo "CCREL_BRIDGE_INTERFACES 44 / 43 / 43; first 42 identical; conclusions identical"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ci ← getConstInfo `Topo.CurveComplexMain.genus_two_contractible
  Topo.DependencyAudit.rejectForbidden
    (Topo.DependencyAudit.parameterDependencies env ci.type)
    #[`ContractibleSpace,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
      `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush]
    "Final main parameter hides a project obligation or Hatcher premise"
  Topo.DependencyAudit.rejectForbidden
    (Topo.DependencyAudit.parameterDependencies env ci.type)
    #[`Topo.PLBigonSurgery.DiskAlexander, `Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting, `Topo.GenusTwoInputs.AnnulusIsotopy, `Topo.StandardSubsurfaceCurves.DiskSchoenflies, `Topo.StandardSubsurfaceCurves.BoundaryPreservation]
    "New main parameter hides one of the five discharged inputs"
  logInfo "CCREL_FINAL_CLASSICAL_INPUTS_ONLY"

open Lean Elab Command Meta in
run_cmd do
  let name := `Topo.CurveComplexMain.hatcher_contractible
  let ci ← getConstInfo name
  let actual ← liftTermElabM do
    forallTelescope ci.type fun args _ => do
      let mut names := #[]
      for arg in args do
        let decl ← arg.fvarId!.getDecl
        unless decl.binderInfo == .default do throwError "Non-explicit deriving input"
        names := names.push decl.userName.toString
      pure names
  unless actual == #["c1", "c2a", "c2b", "c4i", "c4ls", "c5g", "c5c", "properArc", "hm"] do
    throwError "Deriving theorem parameter mismatch: {name}: {actual}"
  let env ← getEnv
  Topo.DependencyAudit.rejectForbidden
    (Topo.DependencyAudit.parameterDependencies env ci.type)
    #[`ContractibleSpace,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
      `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
      `Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching,
      `Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix,
      `Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary]
    "Deriving input hides a work specification or Hatcher premise"
  logInfo s!"CCREL_DERIVED_PARAMETERS {name}: {actual.size}"

open Lean Elab Command Meta in
run_cmd do
  let name := `Topo.MarkedSphere.SurgerySpecifications.nonloopdiskside_proved
  let ci ← getConstInfo name
  let actual ← liftTermElabM do
    forallTelescope ci.type fun args _ => do
      let mut names := #[]
      for arg in args do
        let decl ← arg.fvarId!.getDecl
        unless decl.binderInfo == .default do throwError "Non-explicit deriving input"
        names := names.push decl.userName.toString
      pure names
  unless actual == #["hT", "hJ", "hN", "hPS", "hA"] do
    throwError "Deriving theorem parameter mismatch: {name}: {actual}"
  let env ← getEnv
  Topo.DependencyAudit.rejectForbidden
    (Topo.DependencyAudit.parameterDependencies env ci.type)
    #[`ContractibleSpace,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
      `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
      `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
      `Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching,
      `Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix,
      `Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary]
    "Deriving input hides a work specification or Hatcher premise"
  logInfo s!"CCREL_DERIVED_PARAMETERS {name}: {actual.size}"

open Lean Elab Command Meta in
run_cmd do
  let info ← getConstInfo `Topo.CurveComplexMain.genus_two_contractible_of_homeomorph
  liftTermElabM do
    forallTelescope info.type fun args _ => do
      unless args.size == 43 do throwError "Homeomorphism interface telescope size changed"
      let first ← args[0]!.fvarId!.getDecl
      let second ← args[1]!.fvarId!.getDecl
      let third ← args[2]!.fvarId!.getDecl
      unless first.binderInfo == .implicit && second.binderInfo == .instImplicit &&
          third.binderInfo == .default && third.userName == `h do
        throwError "Homeomorphism interface structural parameters changed"
      let expected := #["c1", "c1r", "c3", "c2a", "c2b", "c4i", "c4ls", "c4m", "hS", "hB", "c5e", "c5g", "c5c", "properArc", "hm", "hHcone", "hMC", "hCC", "hBH", "hDCC", "hOCC", "hE", "hTC", "hSquare", "hPower", "curveG", "curveP", "curveC", "curveT", "curveI", "curveB", "curveE", "interiorG", "interiorB", "annulusC", "disjointA", "interiorE", "parallel", "closedBaer", "closedSlopes"]
      for i in [0:expected.size] do
        let d ← args[i+3]!.fvarId!.getDecl
        unless d.binderInfo == .default && d.userName.toString == expected[i]! do
          throwError "Homeomorphism classical inputs changed"
      logInfo "CCREL_HOMEOMORPH 40 classical inputs plus type, topology and supplied homeomorphism"
