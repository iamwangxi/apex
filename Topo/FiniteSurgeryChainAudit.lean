import Topo.FiniteSurgeryChainFiltration
import Topo.ClassicalCurveContractibilityAssembly
import Lean.Util.CollectAxioms

/-! Exhaustive provenance and kernel-dependency audit for checkpoint FiniteSurgeryChain. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.FiniteSurgeryChainContiguity, `Topo.FiniteSurgeryChainFiniteSurgery, `Topo.FiniteSurgeryChainPosition,
    `Topo.FiniteSurgeryChainSphere, `Topo.FiniteSurgeryChainCertificates, `Topo.FiniteSurgeryChainFiltration]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"FINITE_SURGERY_CHAIN_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"FiniteSurgeryChain exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let ci ← getConstInfo `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE n _ body _ := ty do
    params := params.push n
    ty := body
  let expected := #[`c1, `c1r, `c3, `c1e, `c2a, `c2b, `c4i, `c4l, `c4m, `c4d,
    `c5e, `c5g, `c5c, `c5s, `fill, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hHR, `hHatcher, `curveG, `curveP, `curveC,
    `curveA, `curveT, `curveI, `curveL, `curveN, `curveS]
  unless params == expected do
    throwError "Unexpected final parameters: {params}"
  let status := "FiniteSurgeryChain status audit: original final theorem unchanged; "
  logInfo m!"{status}hHatcher remains among {params.size} parameters."
