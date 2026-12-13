import Topo.GenusTwoDeletionBridge
import Topo.GenusTwoCurveExamples
import Topo.GenusTwoSphereClassical
import Lean.Util.CollectAxioms

/-! Print and reject forbidden dependencies for EVERY declaration from the
twelve new mathematical modules, including private pattern-match helpers,
constructors, recursors, and generated proof auxiliaries. The command builds
identifiers from kernel names, so numeric private-name components are retained.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.GenusTwoPolygon, `Topo.SurfaceCurveClasses, `Topo.GenusTwoClassicalInputs,
    `Topo.SeparatingCurveGeometry, `Topo.GenusTwoCoverInputs, `Topo.OneHoledTorusFarey,
    `Topo.SeparatingLinkGeometry, `Topo.SeparatingLink, `Topo.GenusTwoDeletionBridge,
    `Topo.GenusTwoSphereComplex, `Topo.GenusTwoCurveExamples, `Topo.GenusTwoSphereClassical]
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
  logInfo m!"GenusTwoCurveGeometry exhaustive dependency audit: {names.size} declarations; whitelist passed."
