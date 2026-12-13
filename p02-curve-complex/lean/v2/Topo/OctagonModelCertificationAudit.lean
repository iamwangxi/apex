import Topo.OctagonCellDecomposition
import Topo.OctagonConformalAtlas
import Topo.GenusTwoHomeomorphismContractibility
import Lean.Util.CollectAxioms

/-! Kernel-dependency audit of all declarations in the new certification namespaces. -/
open scoped Manifold ContDiff
set_option pp.universes true

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let prefixes := [
    "Topo.GenusTwo.OctagonCells",
    "Topo.GenusTwo.HolomorphicCoordinates",
    "Topo.SurfaceCurves.HomeomorphismTransport",
    "Topo.GenusTwo.HomeomorphismTransport",
    "_private.Topo.OctagonAnalyticVertexChart"]
  let names := env.constants.toList.map Prod.fst |>.filter
    (fun n ↦ prefixes.any (fun p ↦ p.isPrefixOf n.toString))
  let names := names.toArray.qsort (fun a b ↦ a.toString < b.toString)
  for name in names do
    let dependencies ← Lean.collectAxioms name
    for dependency in dependencies do
      unless [`propext, `Classical.choice, `Quot.sound].contains dependency do
        throwError "Unexpected kernel dependency in {name}: {dependency}"
    elabCommand (← `(command| #check $(mkIdent name)))
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"CERTIFICATION_AUDIT_OK: {names.size} declarations"
