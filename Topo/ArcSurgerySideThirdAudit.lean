import Topo.DependencyAudit
import Topo.ArcSurgerySideCommonWindow
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let oldModules := #[`Topo.ArcSurgeryTaskSide, `Topo.ArcSurgeryTaskSideQuarter,
    `Topo.ArcSurgeryTaskSideAxes, `Topo.ArcSurgeryTaskSideEndpoints, `Topo.ArcSurgeryTaskSideCap,
    `Topo.ArcSurgerySideStraight, `Topo.ArcSurgeryTaskSideGlobal,
    `Topo.ArcSurgerySideBoundaryStrip, `Topo.ArcSurgerySidePanels, `Topo.ArcSurgerySideSeams,
    `Topo.ArcSurgerySidePanelShrink]
  let newModules := #[`Topo.ArcSurgerySideRectangle, `Topo.ArcSurgerySideRectSeam,
    `Topo.ArcSurgerySideBand, `Topo.ArcSurgerySidePositiveBands,
    `Topo.ArcSurgerySideNormalMatch, `Topo.ArcSurgerySideCommonWindow]
  let mut names : Array Name := #[]
  let mut fresh : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx]!
      if oldModules.contains m || newModules.contains m then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
        if newModules.contains m then
          fresh := fresh.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"SIDE3_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"SIDE3 exhaustive audit: {names.size} declarations; {fresh.size} fresh; whitelist passed."
  let forbidden := #[`Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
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
  logInfo m!"SIDE3 dependency audit: {seen.size} constants; no work specs or descent."

#check Topo.MarkedSphere.ArcSurgeryTaskSide.RectSeam.exists_seamed_split
#check Topo.MarkedSphere.ArcSurgeryTaskSide.PositiveBands.exists_ordered_bands
#check Topo.MarkedSphere.ArcSurgeryTaskSide.NormalMatch.align
#check Topo.MarkedSphere.ArcSurgeryTaskSide.CommonWindow.exists_window
#check Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide
