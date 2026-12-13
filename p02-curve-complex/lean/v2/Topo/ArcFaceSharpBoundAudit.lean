import Topo.ArcFaceSharpBound
import Lean.Util.CollectAxioms

/-! Exhaustive kernel-dependency inventory and the six-input signature check. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.ArcFaceSmallRegions, `Topo.ArcFaceSharpBound]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        match ci with
        | .axiomInfo _ => throwError "Unproved declaration: {n}"
        | .opaqueInfo _ => throwError "Hidden implementation: {n}"
        | _ => pure ()
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"ARC_FACE_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"Arc-face exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let ci ← getConstInfo `Topo.ArcFaceSharpBound.face_card_le_twelve
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE p _ body _ := ty do
    params := params.push p
    ty := body
  unless params == #[`c1, `c1r, `c3, `c2a, `c4i, `c4ls, `s, `hs] do
    throwError "Unexpected main theorem parameters: {params}"
  let some value := ci.value? (allowOpaque := true) | throwError "Missing proof"
  unless value.getUsedConstants.contains `Topo.OpenEdgeFlatness.openEdgeLocalFlatness do
    throwError "The proved local-flatness theorem was not substituted"
  logInfo "Arc-face signature audit: exactly six existing classical inputs; proved local flatness."

#check Topo.ArcFaceSharpBound.face_card_le_twelve
#check Topo.ArcFaceSharpBound.bad_card_le_twelve
#check Topo.ArcFaceSharpBound.simplex_dimension_le_eleven
#check Topo.ArcFaceSharpBound.stage_twelve_eq_arcComplex
#check Topo.ArcFaceSharpBound.stratum_eq_empty_of_twelve_lt
#check Topo.ArcFaceSharpBound.twelve_edges_triangle_regions
