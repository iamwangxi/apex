import Topo.DependencyAudit
import Topo.ArcSurgerySideTaskInitial
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgerySideInitialMatch, `Topo.ArcSurgerySideInitialExtend,
    `Topo.ArcSurgerySideInitialParent, `Topo.ArcSurgerySideInitialEndpoint,
    `Topo.ArcSurgerySideTaskInitial]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"INITIAL_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"INITIAL exhaustive audit: {names.size} declarations; whitelist passed."
  let forbidden := #[`Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching,
    `Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
    `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
    `Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.MarkedSphere.FiniteSurgeryChain.crossingRank, `Topo.MarkedSphere.FiniteSurgeryChain.finiteComplexity,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.Complex.contractible_of_finiteInclusionsNull,
    `Topo.MarkedSphere.SurgerySpecifications.surgery_supplier,
    `Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs]
  let seen := Topo.DependencyAudit.reachable env names
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Forbidden proof dependency: {n}"
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx]! == `Topo.ArcSurgerySideSplitReduction then
        throwError "Forbidden reduction dependency: {n}"
  logInfo m!"INITIAL dependency audit: {seen.size} constants; no other work specs, original target, or descent."

#check Topo.MarkedSphere.ArcSurgerySideSplit.initialCrossingPrefix_proved
#print axioms Topo.MarkedSphere.ArcSurgerySideSplit.initialCrossingPrefix_proved
