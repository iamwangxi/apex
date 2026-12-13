import Topo.OpenEdgeFlatnessAssembly
import Lean.Util.CollectAxioms

/-! Exhaustive inventory, kernel dependency, and assembly signature checks. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.OpenEdgeCentralChart, `Topo.OpenEdgeArcParameters, `Topo.OpenEdgeTwoRays,
    `Topo.OpenEdgeSectors, `Topo.OpenEdgeLocalFlatnessProof, `Topo.OpenEdgeFlatnessAssembly]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"OPEN_EDGE_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"OpenEdgeFlatness exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let expected := #[`c1, `c1r, `c3, `c2a, `c2b, `c4i, `c4ls, `c4m, `c4d,
    `c5e, `c5g, `c5c, `c5s, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hHR, `hHatcher, `curveG, `curveP, `curveC,
    `curveA, `curveT, `curveI, `curveL, `curveN, `curveS]
  for n in #[`Topo.OpenEdgeFlatness.genus_two_contractible_direct,
      `Topo.OpenEdgeFlatness.conditional_contractibility_chain_direct] do
    let ci ← getConstInfo n
    let mut ty := ci.type
    let mut params : Array Name := #[]
    while let .forallE p _ body _ := ty do
      params := params.push p
      ty := body
    unless params == expected do
      throwError "Unexpected final parameters: {params}"
    let some value := ci.value? (allowOpaque := true) | throwError "Missing proof: {n}"
    let mut body := value
    for p in params do
      let .lam q _ rest _ := body | throwError "Missing proof binder {p}: {n}"
      unless q == p && rest.hasLooseBVar 0 do
        throwError "Unused or mismatched proof parameter {p}: {n}"
      logInfo m!"OPEN_EDGE_USED {n} {p}"
      body := rest
    unless value.getUsedConstants.contains `Topo.OpenEdgeFlatness.openEdgeLocalFlatness do
      throwError "Assembly did not substitute the proved C1e: {n}"
  let flat ← getConstInfo `Topo.OpenEdgeFlatness.openEdgeLocalFlatness
  unless flat.type == .const `Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem [] do
    throwError "C1e proof has an unexpected type or extra parameters"
  logInfo "OpenEdgeFlatness parameter audit: exactly 33 original remaining inputs; proved C1e substituted."

run_cmd do
  let env ← getEnv
  for newName in #[`Topo.OpenEdgeFlatness.genus_two_contractible_direct,
      `Topo.OpenEdgeFlatness.conditional_contractibility_chain_direct] do
    let oldName := if newName == `Topo.OpenEdgeFlatness.genus_two_contractible_direct then
      `Topo.CurveComplexContractibility.genus_two_contractible_direct else
      `Topo.CurveComplexContractibility.conditional_contractibility_chain_direct
    let old ← getConstInfo oldName
    let new ← getConstInfo newName
    let mut oldTy := old.type
    let mut newTy := new.type
    for _ in [:3] do
      let .forallE p a rest bi := oldTy | throwError "Missing old initial binder"
      let .forallE q b tail bj := newTy | throwError "Missing new initial binder"
      unless p == q && a == b && bi == bj do
        throwError "Initial binder changed"
      oldTy := rest
      newTy := tail
    let .forallE p a rest _ := oldTy | throwError "Missing old C1e binder"
    unless p == `c1e && a == .const `Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem [] do
      throwError "Unexpected old fourth input"
    let oldTail := rest.instantiate1 (.const `Topo.OpenEdgeFlatness.openEdgeLocalFlatness [])
    unless oldTail == newTy do
      throwError "Remaining parameter types or conclusion changed"
    unless env.contains newName do
      throwError "Missing new final theorem"
  logInfo "OpenEdgeFlatness signature audit: old type with only c1e eliminated; all other binder types and result unchanged."
