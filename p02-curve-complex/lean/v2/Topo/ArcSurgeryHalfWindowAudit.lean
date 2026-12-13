import Topo.DependencyAudit
import Topo.ArcSurgeryHalfWindow
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcSurgeryHalfWindowFold, `Topo.ArcSurgeryHalfWindowScale,
    `Topo.ArcSurgeryHalfWindowPatch, `Topo.ArcSurgeryHalfWindowExit, `Topo.ArcSurgeryHalfWindowLeg,
    `Topo.ArcSurgeryHalfWindowFiber, `Topo.ArcSurgeryHalfWindowRetained, `Topo.ArcSurgeryHalfWindowAxis,
    `Topo.ArcSurgeryHalfWindowZero, `Topo.ArcSurgeryHalfWindowFamily, `Topo.ArcSurgeryHalfWindowGuard,
    `Topo.ArcSurgeryHalfWindowMotion, `Topo.ArcSurgeryHalfWindowGlobal]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"HW_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"HW exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.MarkedSphere.HatcherSurgery.HalfWindow.exists_loop_source_retained_guard,
    `Topo.MarkedSphere.HatcherSurgery.HalfWindow.exists_disjoint_retained_windows,
    `Topo.MarkedSphere.HatcherSurgery.HalfWindow.DisjointFiberWindows.normalization,
    `Topo.MarkedSphere.HatcherSurgery.HalfWindow.cut_not_residual]
  let forbidden := #[`Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env roots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular geometric dependency: {n}"
  logInfo m!"HW dependency audit: {seen.size} constants; no surgery supplier or contraction."
