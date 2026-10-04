import Topo.BigonTransportBigonTransport
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.BigonTransportTransport, `Topo.BigonTransportLocalChecks, `Topo.BigonTransportBigonTransport]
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
  logInfo m!"BigonTransport exhaustive audit: {names.size} declarations; whitelist passed."
