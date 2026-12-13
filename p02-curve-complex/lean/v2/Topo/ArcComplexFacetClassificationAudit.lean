import Topo.ArcComplexFacetClassification
import Lean.Util.CollectAxioms

/-! Exhaustive kernel audit of the facet-classification proof modules. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.SaturatedRegionRotation, `Topo.TriangularRegionOrbits,
    `Topo.ArcComplexFacetClassification]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then throwError "Forbidden declaration: {n}"
        match ci with
        | .axiomInfo _ => throwError "Unproved declaration: {n}"
        | .opaqueInfo _ => throwError "Hidden implementation: {n}"
        | _ => pure ()
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"FACET_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"Facet exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let shortInputs := #[`c1, `c1r, `c3, `c2a, `c2b, `c5g, `c5c, `properArc, `alexander]
  let fullInputs := #[`c1, `c1r, `c3, `c2a, `c2b, `c4i, `c4ls,
    `c5g, `c5c, `properArc, `alexander]
  let checks := #[
    (`Topo.ArcComplexFacetClassification.maximal_is_triangulation, shortInputs ++ #[`s, `hs]),
    (`Topo.ArcComplexFacetClassification.maximal_face_card_eq_twelve, shortInputs ++ #[`s, `hs]),
    (`Topo.ArcComplexFacetClassification.maximal_iff_triangulation, fullInputs ++ #[`s]),
    (`Topo.ArcComplexFacetClassification.maximal_iff_twelve, fullInputs ++ #[`s])]
  for (name, expected) in checks do
    let ci ← getConstInfo name
    let mut ty := ci.type
    let mut params : Array Name := #[]
    while let .forallE p _ body _ := ty do
      params := params.push p
      ty := body
    unless params == expected do
      throwError "Unexpected parameters for {name}: {params}"
  logInfo "Facet signature audit: nine existing inputs for maximality to triangulation; eleven for iff."

#check Topo.ArcComplexFacetClassification.maximal_is_triangulation
#check Topo.ArcComplexFacetClassification.maximal_face_card_eq_twelve
#check Topo.ArcComplexFacetClassification.maximal_iff_triangulation
#check Topo.ArcComplexFacetClassification.maximal_iff_twelve
#check Topo.TriangularRegionOrbits.triangle_region_shape
