import Topo.PolygonCoverBridge
import Topo.PolygonDiskCharts
import Lean.Util.CollectAxioms

/-! Exhaustive dependency audit, including constructors, recursors, private helpers,
and generated proof declarations from every new mathematical module. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.PolygonRelations, `Topo.PolygonHausdorff, `Topo.PolygonInteriorChart,
    `Topo.PolygonBoundary, `Topo.PolygonCollar, `Topo.PolygonEdgeBand, `Topo.PolygonEdgePatch,
    `Topo.PolygonEdgeChart, `Topo.PolygonRegularity, `Topo.PolygonVertexLink,
    `Topo.PolygonVertexSectors, `Topo.PolygonVertexPL, `Topo.PolygonVertexSquare,
    `Topo.PolygonVertexInjectivity, `Topo.PolygonVertexNeighborhood, `Topo.PolygonVertexChart,
    `Topo.PolygonCoverBridge, `Topo.PolygonDiskCharts]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"GenusTwoSurfaceRegularity exhaustive dependency audit: {names.size} declarations; whitelist passed."
