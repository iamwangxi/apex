import Topo.DependencyAudit
import Topo.CappedTorusInterior
import Topo.CappedTorusPuncturedMotion
import Lean.Util.CollectAxioms

/-! Exhaustive audit of the new mathematical declarations. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.CappedTorusPolygon, `Topo.CappedTorusRelations,
    `Topo.CappedTorusHausdorff, `Topo.CappedTorusCapping, `Topo.CappedTorusGluing,
    `Topo.CappedTorusSectors, `Topo.CappedTorusSquareCoordinates, `Topo.CappedTorusSquareFibers,
    `Topo.CappedTorusSquareHomeomorph, `Topo.CappedTorusPointCorrection,
    `Topo.CappedTorusStandardTorus, `Topo.CappedTorusInterior, `Topo.CappedTorusPuncturedMotion]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"CAPPED_TORUS_MODEL_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"CappedTorusModel exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.CappedTorusModel.CappedPolygon.cappedStandardHomeomorph,
    `Topo.CappedTorusModel.CappedPolygon.complementHomeomorph,
    `Topo.CappedTorusModel.CappedPolygon.standardInsideInclude_isOpenEmbedding,
    `Topo.CappedTorusModel.PointCorrection.correctedPunctured_endpoint]
  let forbidden := #[`Topo.GenusTwoInputs.TorusSlopes,
    `Topo.GenusTwoInputs.TorusSlopeClassification,
    `Topo.GenusTwoInputs.IncompressibleIsotopy,
    `Topo.GenusTwoInputs.SubsurfaceIntersection]
  for root in roots do
    let visited := Topo.DependencyAudit.reachable env #[root]
    for n in visited.toArray do
      if forbidden.contains n then
        throwError "Forbidden curve input dependency {root}: {n}"
    logInfo m!"CappedTorusModel independence audit: {root}; {visited.size} constants; passed."

#print Topo.CappedTorusModel.CappedPolygon.cappedStandardHomeomorph
#print Topo.CappedTorusModel.CappedPolygon.complementHomeomorph
#print Topo.CappedTorusModel.CappedPolygon.standardInsideInclude_isOpenEmbedding
#print Topo.CappedTorusModel.PointCorrection.exists_point_fixed_motion
#print Topo.CappedTorusModel.PointCorrection.correctedPunctured_endpoint
