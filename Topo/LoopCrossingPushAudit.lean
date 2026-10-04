import Topo.DependencyAudit
import Topo.LoopCrossingPush
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.LoopCrossingPushGraph, `Topo.LoopCrossingPushPush,
    `Topo.LoopCrossingPushGerm, `Topo.LoopCrossingPushWindows,
    `Topo.LoopCrossingPushChart, `Topo.LoopCrossingPushNormalize, `Topo.LoopCrossingPush]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"LOOP_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    for ax in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"LOOP exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let forbidden := #[`Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide,
    `Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush,
    `Topo.MarkedSphere.SurgerySpecifications.push_of_specs,
    `Topo.MarkedSphere.SurgerySpecifications.surgery_supplier,
    `Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs,
    `Topo.MarkedSphere.FiniteSurgeryChain.SurgeryStep,
    `Topo.MarkedSphere.FiniteSurgeryChain.crossingRank,
    `Topo.MarkedSphere.FiniteSurgeryChain.finiteComplexity,
    `Topo.Complex.FiniteSurgeryChain.VertexMap.exists_chain_to_star,
    `Topo.Complex.contractible_of_finiteInclusionsNull]
  let mut valueRoots : Array Name := #[]
  for root in #[`Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved] do
    let ci ← getConstInfo root
    if let some value := ci.value? (allowOpaque := true) then
      valueRoots := valueRoots ++ value.getUsedConstants
  let seen := Topo.DependencyAudit.reachable env valueRoots
  for n in seen.toArray do
    if forbidden.contains n then
      throwError "Forbidden proof-value dependency: {n}"
  logInfo m!"LOOP proof audit: {seen.size} value dependencies; no work-spec consumption, ranks or contraction."

#check Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved
#print axioms Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved

#check (Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved :
  Topo.ClassicalInputs.JordanSchoenflies → Topo.PLBigonSurgery.ProperDiskArcSchoenflies →
    Topo.PLBigonSurgery.DiskAlexander → Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush)
