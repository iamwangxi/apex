import Topo.DependencyAudit
import Topo.SurgerySpecifications
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx]! == `Topo.SurgerySpecifications then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"SPLIT_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"SPLIT exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
    `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.PushData]
  let forbidden := #[`Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.MarkedSphere.FiniteSurgeryChain.crossingRank, `Topo.MarkedSphere.FiniteSurgeryChain.finiteComplexity,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.Complex.contractible_of_finiteInclusionsNull,
    `Topo.MarkedSphere.SurgerySpecifications.surgery_supplier,
    `Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs]
  let seen := Topo.DependencyAudit.reachable env roots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Forbidden work-interface dependency: {n}"
  logInfo m!"SPLIT interface audit: {seen.size} constants; no ranks, supplier, chain or contraction."
