import Topo.LiftReverseAdjacencyExamples
import Lean.Util.CollectAxioms

/-! Print dependencies of EVERY new mathematical declaration, including
structure projections, recursors, private auxiliaries, and generated names.
The three standard logical axioms are the entire allowed list. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.CurvePairCoordinates, `Topo.LiftReverseAdjacencyMarkedTransport,
    `Topo.LiftReverseAdjacencyCoverTransport, `Topo.LiftReverseAdjacencyStandardPairs, `Topo.LiftReverseAdjacencyReverse,
    `Topo.LiftReverseAdjacencyDictionaryBridge, `Topo.LiftReverseAdjacencyExamples]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"LiftReverseAdjacency exhaustive dependency audit: {names.size} declarations; whitelist passed."
