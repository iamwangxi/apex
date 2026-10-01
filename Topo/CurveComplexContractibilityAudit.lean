import Topo.CurveComplexContractibilityAssembly
import Lean.Util.CollectAxioms

/-! Exhaustive declaration, parameter-use and dependency audit for CurveComplexContractibility. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.TamedOpenEdgeTransport, `Topo.LegalArcBudget, `Topo.LegalArcCone,
    `Topo.LegalArcUniformBound, `Topo.LegalArcRetraction, `Topo.CurveComplexContractibilityAssembly]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"CONTRACTIBILITY_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"CurveComplexContractibility exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let expected := #[`c1, `c1r, `c3, `c1e, `c2a, `c2b, `c4i, `c4ls, `c4m, `c4d,
    `c5e, `c5g, `c5c, `c5s, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hHR, `hHatcher, `curveG, `curveP, `curveC,
    `curveA, `curveT, `curveI, `curveL, `curveN, `curveS]
  for n in #[`Topo.CurveComplexContractibility.genus_two_contractible_direct,
      `Topo.CurveComplexContractibility.conditional_contractibility_chain_direct] do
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
      logInfo m!"CONTRACTIBILITY_USED {n} {p}"
      body := rest
  logInfo "CurveComplexContractibility final parameter audit: exactly 34 individually named, used inputs."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.CurveComplexContractibility.genus_two_contractible_direct,
    `Topo.CurveComplexContractibility.real_strongDeformationRetraction_X, `Topo.CurveComplexContractibility.real_budget_for_layer]
  let forbidden := #[`Topo.ConditionalCurveContractibility.SameBaseLoopFillings,
    `Topo.RealRibbon.Certificate.LoopFillings,
    `Topo.RealRibbon.Certificate.model_legal_of_loopFillings,
    `Topo.ClassicalInputs.BasedLoopIsotopy,
    `Topo.ConditionalCurveContractibility.real_budget_for_layer, `Topo.ConditionalCurveContractibility.real_coneHypothesis,
    `Topo.ConditionalCurveContractibility.bad_card_le_1920, `Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_X,
    `Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical]
  for root in roots do
    let mut visited : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      unless visited.contains n do
        visited := visited.insert n
        if forbidden.contains n then
          throwError "Legacy filling dependency {root}: {n}"
        if let some ci := env.find? n then
          for e in #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray do
            todo := e.foldConsts (init := todo) fun c acc ↦
              if visited.contains c then acc else acc.push c
    unless visited.contains `Topo.RealRibbon.realFaceLegal do
      throwError "The completed RealRibbonLegality face theorem is not used: {root}"
    logInfo m!"CurveComplexContractibility dependency audit: {root}; {visited.size} constants; \
      RealRibbonLegality face theorem used; legacy filling interfaces absent."
