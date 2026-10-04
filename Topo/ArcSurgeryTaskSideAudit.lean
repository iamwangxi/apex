import Topo.DependencyAudit
import Topo.ArcSurgeryTaskSide
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgeryTaskSide, `Topo.ArcSurgeryTaskSideQuarter,
    `Topo.ArcSurgeryTaskSideAxes, `Topo.ArcSurgeryTaskSideEndpoints, `Topo.ArcSurgeryTaskSideCap]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"SIDE_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"SIDE exhaustive audit: {names.size} declarations; whitelist passed."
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
  logInfo m!"SIDE dependency audit: {seen.size} constants; no work specs or descent."

#check Topo.MarkedSphere.HatcherSurgery.CutData.exists_raw_corner_patch
#check Topo.MarkedSphere.HatcherSurgery.CutData.exists_raw_endpoint_patches
#check Topo.MarkedSphere.HatcherSurgery.CutData.exists_disjoint_raw_endpoint_patches
#check Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide
