import Topo.OctagonOrientationPreserving
import Topo.OctagonStandardCWComplex
import Lean.Util.CollectAxioms

/-! Complete dependency and type audit of analytic transitions and the standard CW adapter. -/
open scoped Manifold ContDiff
set_option pp.universes true

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter
    (fun n ↦ "Topo.GenusTwo.AnalyticTransitions".isPrefixOf n.toString ||
      "Topo.GenusTwo.CWCertification".isPrefixOf n.toString)
  let names := names.toArray.qsort (fun a b ↦ a.toString < b.toString)
  for name in names do
    let dependencies ← Lean.collectAxioms name
    for dependency in dependencies do
      unless [`propext, `Classical.choice, `Quot.sound].contains dependency do
        throwError "Unexpected kernel dependency in {name}: {dependency}"
    elabCommand (← `(command| #check $(mkIdent name)))
    elabCommand (← `(command| #print axioms $(mkIdent name)))
  logInfo m!"ANALYTIC_MANIFOLD_AUDIT_OK: {names.size} declarations"
