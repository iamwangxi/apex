import Topo.BranchRadialNormalizationExamples
import Topo.BranchRadialNormalizationSphereSanity
import Topo.BranchRadialNormalizationTangentPolar
import Lean.Util.CollectAxioms

/-! Exhaustive audit, including private proofs and generated declarations. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.BranchRadialNormalizationPolar, `Topo.BranchRadialNormalizationChart, `Topo.BranchRadialNormalizationNormalization,
    `Topo.BranchRadialNormalizationIsolation, `Topo.BranchRadialNormalizationSquare, `Topo.BranchRadialNormalizationBranchNormalization,
    `Topo.BranchRadialNormalizationProper, `Topo.BranchRadialNormalizationTangentPolar, `Topo.BranchRadialNormalizationExamples, `Topo.BranchRadialNormalizationSphereSanity]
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
  logInfo m!"BranchRadialNormalization exhaustive dependency audit: {names.size} declarations; whitelist passed."
