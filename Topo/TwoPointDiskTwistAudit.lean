import Topo.TwoPointDiskTwistAssembly
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.TwoPointDiskModel, `Topo.TwoPointDiskInputs,
    `Topo.TwoPointDiskIsotopy, `Topo.TwoPointDiskAssembly, `Topo.TwoPointArcRecovery,
    `Topo.MarkedMappingClasses, `Topo.TwoPointMarkedDisks, `Topo.HalfTwistMarkAction,
    `Topo.StandardTwistInputs, `Topo.HalfTwistRigidityProof, `Topo.TwoPointDiskTwistAssembly]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"TWO_POINT_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"TwoPointDiskTwist exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let ci ← getConstInfo `Topo.TwoPointDiskTwist.genus_two_contractible_of_schoenflies_braid
  let expected := #[`c1, `c1r, `c3, `c1e, `c2a, `c2b, `c4i, `c4ls, `c4m,
    `hS, `hB, `c5e, `c5g, `c5c, `c5s, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hHR, `hHatcher, `curveG, `curveP, `curveC,
    `curveA, `curveT, `curveI, `curveL, `curveN, `curveS]
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE p _ body _ := ty do
    params := params.push p
    ty := body
  unless params == expected do
    throwError "Unexpected final parameters: {params}"
  let some value := ci.value? (allowOpaque := true) | throwError "Missing proof"
  let mut body := value
  for p in params do
    let .lam q _ rest _ := body | throwError "Missing proof binder {p}"
    unless q == p && rest.hasLooseBVar 0 do throwError "Unused parameter {p}"
    logInfo m!"TWO_POINT_USED {p}"
    body := rest
  logInfo "TwoPointDiskTwist final parameter audit: C4d replaced by hS and hB; 33 other inputs unchanged."

run_cmd do
  let env ← getEnv
  let root := `Topo.TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid
  let forbidden := #[`Topo.ClassicalInputs.InteriorEndpointIsotopy,
    `Topo.ClassicalInputs.MixedEndpointIsotopy,
    `Topo.TwistClassical.HalfTwistRigidity,
    `Topo.DiskArc.JordanDiskCharts.Patch.core_class_unique]
  let mut visited : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless visited.contains n do
      visited := visited.insert n
      if forbidden.contains n then throwError "Forbidden circular dependency {n}"
      if let some ci := env.find? n then
        for e in #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray do
          todo := e.foldConsts (init := todo) fun c acc ↦
            if visited.contains c then acc else acc.push c
  unless visited.contains `Topo.TwoPointDiskTwist.disk_arcs_isotopic &&
      visited.contains `Topo.TwoPointDiskTwist.halfTwist_zpow_standardArc do
    throwError "Missing stabilizer correction"
  logInfo m!"TwoPointDiskTwist C4d dependency audit: {visited.size} declarations; no circular arc-class input."

run_cmd do
  let root := `Topo.TwoPointDiskTwist.halfTwistRigidity_of_square_power_schoenflies_braid
  let env ← getEnv
  let forbidden := #[`Topo.ClassicalInputs.DiskInteriorEndpointIsotopy,
    `Topo.GenusTwoCoverInputs.nonloop_isotopy_descends_by_twists,
    `Topo.GenusTwoDictionary.psi_injective,
    `Topo.GenusTwoDictionary.psiArcClass_injective]
  let mut visited : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless visited.contains n do
      visited := visited.insert n
      if forbidden.contains n then throwError "Circular HR dependency {n}"
      if let some ci := env.find? n then
        for e in #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray do
          todo := e.foldConsts (init := todo) fun c acc ↦
            if visited.contains c then acc else acc.push c
  for n in #[`Topo.TwoPointDiskTwist.arc_recovery_of_boundary_isotopy,
      `Topo.TwoPointDiskTwist.two_point_side_transport,
      `Topo.TwoPointDiskTwist.two_point_disk_global_recovery,
      `Topo.TwoPointDiskTwist.disk_arcs_isotopic,
      `Topo.TwoPointDiskTwist.square_classes_equal_or_inverse] do
    unless visited.contains n do throwError "Missing proved HR step {n}"
  logInfo m!"TwoPointDiskTwist HR dependency audit: {visited.size} declarations; recovery steps used; no circular input."

run_cmd do
  let ci ← getConstInfo `Topo.TwoPointDiskTwist.genus_two_contractible_of_standard_disk_twist_inputs
  let expected := #[`c1, `c1r, `c3, `c1e, `c2a, `c2b, `c4i, `c4ls, `c4m,
    `hS, `hB, `c5e, `c5g, `c5c, `c5s, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hSquare, `hPower, `hHatcher, `curveG, `curveP,
    `curveC, `curveA, `curveT, `curveI, `curveL, `curveN, `curveS]
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE p _ body _ := ty do
    params := params.push p
    ty := body
  unless params == expected do throwError "Unexpected fully assembled inputs: {params}"
  let some value := ci.value? (allowOpaque := true) | throwError "Missing proof"
  let mut body := value
  for p in params do
    let .lam q _ rest _ := body | throwError "Missing proof binder {p}"
    unless q == p && rest.hasLooseBVar 0 do throwError "Unused parameter {p}"
    body := rest
  logInfo "TwoPointDiskTwist second assembly: 36 named used inputs; C4d and HR are absent as parameters."
