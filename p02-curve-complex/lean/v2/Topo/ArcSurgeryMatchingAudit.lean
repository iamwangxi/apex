import Topo.DependencyAudit
import Topo.ArcSurgerySideTaskMatching
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgeryMatchingPrepare, `Topo.ArcSurgeryMatchingScale,
    `Topo.ArcSurgeryMatchingContact, `Topo.ArcSurgeryMatchingCorner, `Topo.ArcSurgerySideTaskMatching]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"MATCH_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"MATCH exhaustive audit: {names.size} declarations; whitelist passed."
  let forbidden := #[`Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix,
    `Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
    `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
    `Topo.MarkedSphere.ArcSurgerySideSplit.Reduction.suffix_parent,
    `Topo.MarkedSphere.ArcSurgerySideSplit.Reduction.nonloopDiskSide_of_specs,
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
  logInfo m!"MATCH dependency audit: {seen.size} constants; no other tasks, original target, pushes or descent."

#check Topo.MarkedSphere.ArcSurgerySideTaskMatching.wholeIntervalMatching_proved
#print axioms Topo.MarkedSphere.ArcSurgerySideTaskMatching.wholeIntervalMatching_proved
#check Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching
