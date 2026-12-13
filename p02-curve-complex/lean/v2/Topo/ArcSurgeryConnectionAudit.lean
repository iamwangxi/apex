import Topo.DependencyAudit
import Topo.ArcSurgeryConnection
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgeryConnectionSide, `Topo.ArcSurgeryConnectionRow,
    `Topo.ArcSurgeryConnectionLine, `Topo.ArcSurgeryConnectionBridge, `Topo.ArcSurgeryConnectionChart,
    `Topo.ArcSurgeryConnectionReplace, `Topo.ArcSurgeryConnectionBatch, `Topo.ArcSurgeryConnectionCount,
    `Topo.ArcSurgeryConnectionWindow, `Topo.ArcSurgeryConnectionGuard, `Topo.ArcSurgeryConnectionPrefix]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"HC_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"HC exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.MarkedSphere.HatcherSurgery.FiniteFirstCut.exists_guarded_loop_source,
    `Topo.MarkedSphere.HatcherSurgery.FiniteFirstCut.exists_guarded_source_on_side,
    `Topo.MarkedSphere.HatcherSurgery.Connection.controlled_windows_with_zero_targets,
    `Topo.MarkedSphere.HatcherSurgery.Connection.ambient_align_to_proper_prefix]
  let forbidden := #[`Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env roots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular geometric dependency: {n}"
  logInfo m!"HC dependency audit: {seen.size} constants; no surgery supplier or contraction."
