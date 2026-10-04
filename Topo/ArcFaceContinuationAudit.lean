import Topo.MaximalSimpleArcBoundaries
import Lean.Util.CollectAxioms

/-! Exhaustive dependency audit for all continuation proof modules. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.OctahedralArcGeometry, `Topo.OctahedralTwelveArcFace,
    `Topo.SimpleSphereTriangulationFaces, `Topo.PLRegionArcAccess,
    `Topo.FinitePLSupports, `Topo.MarkedComplementArcExistence,
    `Topo.MaximalArcRegionSaturation, `Topo.SimpleGraphRegionDegree,
    `Topo.CompleteFourArcRegions, `Topo.MaximalSimpleArcBoundaries]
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
    logInfo m!"CONTINUATION_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"Continuation exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let checks := #[
    (`Topo.OctahedralTwelveArcFace.exists_common_twelve_face, #[`c2b]),
    (`Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size,
      #[`c1, `c1r, `c3, `c2a, `c2b, `c4i, `c4ls]),
    (`Topo.OctahedralTwelveArcFace.X_maximum_face_size,
      #[`c1, `c1r, `c3, `c2a, `c2b, `c4i, `c4ls, `c5g, `c5c, `properArc, `alexander]),
    (`Topo.SimpleSphereTriangulationFaces.triangulation_iff_twelve,
      #[`c1, `c1r, `c3, `c2a, `c4i, `c4ls, `c5g, `c5c, `properArc, `alexander, `s]),
    (`Topo.MaximalSimpleArcBoundaries.maximal_has_at_most_three_boundary_labels,
      #[`c1, `c1r, `c3, `c2a, `c2b, `c5g, `c5c, `properArc, `alexander, `s, `hs])]
  for (name, expected) in checks do
    let ci ← getConstInfo name
    let mut ty := ci.type
    let mut params : Array Name := #[]
    while let .forallE p _ body _ := ty do
      params := params.push p
      ty := body
    unless params == expected do
      throwError "Unexpected parameters for {name}: {params}"
  logInfo "Continuation signature audit: main entries have only the listed existing inputs."

#check Topo.OctahedralTwelveArcFace.exists_common_twelve_face
#check Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size
#check Topo.OctahedralTwelveArcFace.X_maximum_face_size
#check Topo.SimpleSphereTriangulationFaces.triangulation_iff_twelve
#check Topo.SimpleSphereTriangulationFaces.triangulation_is_maximal
#check Topo.MaximalArcRegionSaturation.maximal_has_saturated_regions
#check Topo.MaximalSimpleArcBoundaries.maximal_has_at_most_three_boundary_labels
#check Topo.CompleteFourArcRegions.no_four_cofacial
