import Topo.JordanWindingTransport

/-! Exhaustive axiom audit: run the actual `#print axioms` command for EVERY
declaration originating in the eight new mathematical modules, including
structure projections, recursors, instances and compiler-generated proofs.
The whitelist is enforced as an elaboration error, not merely displayed. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Topo.WeakJordanChart, `Topo.JordanPatchArcs,
    `Topo.OneMarkedJordanDisk, `Topo.TwoMarkedJordanDisk, `Topo.JordanClassChart,
    `Topo.JordanPatchCoverage, `Topo.JordanBudgetAssembly, `Topo.JordanWindingTransport]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        let axs ← collectAxioms name
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {name}"
        elabCommand (← `(#print axioms $(mkIdent name)))
        count := count + 1
  logInfo m!"JordanDiskCharts exhaustive declaration audit passed: {count} declarations"

-- Named classical propositions are DEFINITIONS, not their proofs.
#print axioms Topo.ClassicalInputs.ArcNonseparation
#print axioms Topo.ClassicalInputs.DiskPatch
#print axioms Topo.ClassicalInputs.MixedEndpointIsotopy
#print axioms Topo.ClassicalInputs.DiskInteriorEndpointIsotopy
#print axioms Topo.ClassicalInputs.DiskPointTransport
#print axioms Topo.ClassicalInputs.localIsotopic_global
#print axioms Topo.ClassicalInputs.DiskInteriorEndpointIsotopy.global
#print axioms Topo.AmbientIsotopy.extendByIdentity

-- Existing coordinate and boundary-collar proofs used by the new transports.
#print axioms Topo.DiskArc.Patch.patchCoordinates
#print axioms Topo.DiskArc.Patch.oneFrame_exists
#print axioms Topo.DiskArc.Patch.twoFrame_exists
#print axioms Topo.DiskArc.Patch.linearDiskHomotopy_inside
#print axioms Topo.DiskArc.Patch.collarHomotopy
#print axioms Topo.DiskArc.Patch.collarHomotopy_inside
#print axioms Topo.DiskArc.Geometry.simpleSpokeClass_equiv
#print axioms Topo.DiskArc.Geometry.radialCore_spoke_disjoint
#print axioms Topo.MarkedSphere.edge_iff_interiorDisjoint
#print axioms Topo.Budget.coneHypothesis_of_local_budget
