import Topo.DependencyAudit
import Topo.ArcSurgerySideSplitReduction
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgerySideSplit, `Topo.ArcSurgerySideSplitReduction]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"SIDESPLIT_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"SIDESPLIT exhaustive audit: {names.size} declarations; whitelist passed."
  let forbidden := #[`Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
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
  logInfo m!"SIDESPLIT dependency audit: {seen.size} constants; no pushes or descent."
  let specs := #[`Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching,
    `Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix,
    `Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary]
  for root in specs do
    let visited := Topo.DependencyAudit.reachable env #[root]
    for n in visited.toArray do
      if (specs.contains n && n != root) || n == `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide then
        throwError "Non-independent specification {root}: {n}"
      if forbidden.contains n then
        throwError "Forbidden specification dependency {root}: {n}"
    logInfo m!"SIDESPLIT independence: {root}; {visited.size} constants; independent of other work specs and target."

#check Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching
#check Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix
#check Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary
#check Topo.MarkedSphere.ArcSurgerySideSplit.Reduction.nonloopDiskSide_of_specs
#check Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide
