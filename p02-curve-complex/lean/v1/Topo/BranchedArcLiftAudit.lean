import Topo.BranchedArcLiftExamples
import Topo.BranchedArcLiftWedgeHomeomorph
import Topo.BranchedArcLiftCircleMonodromy
import Topo.BranchedArcLiftResults
import Lean.Util.CollectAxioms

/-! Exhaustive audit of every new mathematical declaration, including
private helpers, generated declarations, constructors, and recursors. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.BranchedArcLiftCoverTopology, `Topo.BranchedArcLiftPreimages,
    `Topo.BranchedArcLiftIntervalLift, `Topo.BranchedArcLiftArcCircle, `Topo.BranchedArcLiftLoop,
    `Topo.BranchedArcLiftWedge, `Topo.BranchedArcLiftWedgeHomeomorph, `Topo.BranchedArcLiftBranchLocal,
    `Topo.BranchedArcLiftCircleConnectivity, `Topo.BranchedArcLiftCircleMonodromy, `Topo.BranchedArcLiftResults,
    `Topo.BranchedArcLiftExamples]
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
  logInfo m!"BranchedArcLift exhaustive dependency audit: {names.size} declarations; whitelist passed."
