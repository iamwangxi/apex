import Topo.DependencyAudit
import Topo.NonloopCrossingPush
import Lean.Util.CollectAxioms

open Lean Elab Command

#check Topo.MarkedSphere.SurgerySpecifications.nonloopcrossingpush_proved

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgeryNonloopBoundary, `Topo.ArcSurgeryNonloopWindows,
    `Topo.ArcSurgeryNonloopRadial, `Topo.ArcSurgeryNonloopRadialChart,
    `Topo.ArcSurgeryNonloopNormalize, `Topo.ArcSurgeryNonloopFiberNeighborhood,
    `Topo.ArcSurgeryNonloopAdaptive, `Topo.ArcSurgeryNonloopControl, `Topo.NonloopCrossingPush]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"NONLOOP_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"NONLOOP exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let forbidden := #[`Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
    `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.push_of_specs,
    `Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs,
    `Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.MarkedSphere.FiniteSurgeryChain.crossingRank,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env #[`Topo.MarkedSphere.SurgerySpecifications.nonloopcrossingpush_proved]
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular geometric dependency: {n}"
  logInfo m!"NONLOOP dependency audit: {seen.size} constants; whitelist passed."
