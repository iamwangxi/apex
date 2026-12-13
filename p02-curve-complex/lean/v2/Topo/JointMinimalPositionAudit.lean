import Topo.DependencyAudit
import Topo.JointMinimalPositionFiniteFamily
import Topo.JointMinimalPositionPunctures
import Topo.CurveComplexContractibilityStandard
import Lean.Util.CollectAxioms

/-! Exhaustive declaration provenance and kernel-dependency audit for JointMinimalPosition. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.JointMinimalPositionProperArcs, `Topo.JointMinimalPositionPunctures, `Topo.JointMinimalPositionMinimalInput,
    `Topo.JointMinimalPositionJointPosition, `Topo.JointMinimalPositionFiniteFamily]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"JOINT_MINIMAL_POSITION_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"JointMinimalPosition exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let ci ← getConstInfo `Topo.CurveComplexContractibility.genus_two_contractible
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE n _ body _ := ty do
    params := params.push n
    ty := body
  let expected := #[`c1, `c1r, `c3, `c2a, `c2b, `c4i, `c4ls, `c4m, `hS, `hB,
    `c5e, `c5g, `c5c, `c5s, `hHcone, `hHL, `hMC, `hCC, `hBH, `hDCC, `hOCC,
    `hE, `hTC, `hSquare, `hPower, `hHatcher, `curveG, `curveP, `curveC, `curveA,
    `curveT, `curveI, `curveB, `curveE, `diskJ, `boundary, `interiorG, `interiorB,
    `annulusC, `disjointA, `interiorE, `parallel, `curveS]
  unless params == expected do
    throwError "Unexpected final parameters: {params}"
  logInfo m!"JointMinimalPosition status audit: CurveComplexContractibility unchanged; hHatcher remains among {params.size} parameters."

run_cmd do
  let specs := #[(
      `Topo.MarkedSphere.JointMinimalPosition.exists_pairwise_minimal, #[`ci, `cl, `hm, `s]),
    (`Topo.MarkedSphere.JointMinimalPosition.joint_minimal_representatives, #[`ht, `hg, `ci, `cl, `hm, `β, `s]),
    (`Topo.MarkedSphere.JointMinimalPosition.finite_map_joint_minimal, #[`ht, `hg, `ci, `cl, `hm, `β, `F, `hF, `f])]
  for (n, expected) in specs do
    let ci ← getConstInfo n
    let mut ty := ci.type
    let mut params : Array Name := #[]
    while let .forallE n _ body _ := ty do
      params := params.push n
      ty := body
    unless params == expected do
      throwError "Unexpected gate parameters {n}: {params}"
  logInfo "JointMinimalPosition gate parameter audit: one new textbook input; no hidden certificate supplier."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition,
    `Topo.MarkedSphere.JointMinimalPosition.joint_minimal_representatives,
    `Topo.MarkedSphere.JointMinimalPosition.finite_map_joint_minimal]
  let forbidden := #[`ContractibleSpace, `Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env roots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular or out-of-scope gate dependency: {n}"
  logInfo m!"JointMinimalPosition dependency audit: {seen.size} constants; no contraction or surgery supplier."
