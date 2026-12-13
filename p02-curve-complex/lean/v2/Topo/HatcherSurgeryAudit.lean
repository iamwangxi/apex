import Topo.DependencyAudit
import Topo.HatcherSurgery
import Lean.Util.CollectAxioms

/-! Exhaustive declaration and noncircularity checks for the new modules. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.HatcherSurgeryRawConcat, `Topo.HatcherSurgeryRawCut, `Topo.HatcherSurgeryFirstCut,
    `Topo.HatcherSurgeryNullBridge, `Topo.HatcherSurgeryBranchAlgebra, `Topo.HatcherSurgeryCrossingBound,
    `Topo.HatcherSurgeryRetained, `Topo.HatcherSurgeryAffected, `Topo.HatcherSurgeryLocalElbow,
    `Topo.HatcherSurgeryFiniteCut, `Topo.HatcherSurgeryConcreteArcs, `Topo.HatcherSurgeryConcreteStep,
    `Topo.HatcherSurgeryBoundaryPush, `Topo.HatcherSurgeryAdaptivePush, `Topo.HatcherSurgeryLoopPush,
    `Topo.HatcherSurgeryRetainedCharts, `Topo.HatcherSurgeryTranslatedRow, `Topo.HatcherSurgeryConcreteCut,
    `Topo.HatcherSurgeryConcreteHatcher, `Topo.HatcherSurgeryConcreteHatcherStep]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"HATCHER_SURGERY_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"HatcherSurgery exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let specs := #[
    (`Topo.MarkedSphere.HatcherSurgery.exists_finiteFirstCut,
      #[`ht, `hg, `ci, `cl, `hm, `c2b, `β, `w, `F, `hF, `f, `hp]),
    (`Topo.MarkedSphere.HatcherSurgery.Concrete.concreteSurgeryStep,
      #[`ht, `hg, `hc, `hs, `c2a, `c2b]),
    (`Topo.MarkedSphere.HatcherSurgery.Concrete.concrete_hatcher_step,
      #[`ht, `hg, `hc, `hs, `ci, `cl, `hm, `cm, `c2a, `c2b])]
  for (n, expected) in specs do
    let ci ← getConstInfo n
    let mut ty := ci.type
    let mut params : Array Name := #[]
    while let .forallE n _ body _ := ty do
      params := params.push n
      ty := body
    unless params == expected do
      throwError "Unexpected parameters {n}: {params}"
  logInfo "HatcherSurgery parameter audit: no new classical input and no geometric supplier."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.MarkedSphere.HatcherSurgery.exists_finiteFirstCut]
  let forbidden := #[`Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env roots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular first-cut dependency: {n}"
  logInfo m!"HatcherSurgery first-cut dependency audit: {seen.size} constants; no certificate or chain."

run_cmd do
  let env ← getEnv
  let forbidden := #[`Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.MarkedSphere.FiniteSurgeryChain.inclusion_nullhomotopic_of_chain,
    `Topo.CurveComplexContractibility.genus_two_contractible,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  let seen := Topo.DependencyAudit.reachable env #[`Topo.MarkedSphere.HatcherSurgery.Concrete.concrete_hatcher_step]
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Circular concrete certificate dependency: {n}"
  logInfo m!"HatcherSurgery concrete Hatcher dependency audit: {seen.size} constants; no chain or contraction."
