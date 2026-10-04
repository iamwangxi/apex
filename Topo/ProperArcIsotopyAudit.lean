import Topo.ClassicalInputExamples
import Topo.LocalDiskArcs

/-! ProperArcIsotopy: corrected C4 specifications, endpoint-crossing exclusions, concrete
proper-homotopy sanity checks, and the relevant downstream interfaces.
Every printed dependency must belong to {propext, Classical.choice, Quot.sound}.
The classical inputs below are proposition definitions, not proofs or axioms.
-/

#print axioms Topo.ClassicalInputs.SegmentHomotopy
#print axioms Topo.ClassicalInputs.SegmentInteriorAvoidsMarks
#print axioms Topo.ClassicalInputs.ProperSegmentHomotopy
#print axioms Topo.ClassicalInputs.SegmentInteriorAvoidsMarks.ne_mark
#print axioms Topo.ClassicalInputs.SegmentInteriorAvoidsMarks.not_of_hits_mark
#print axioms Topo.ClassicalInputs.ProperSegmentHomotopy.toSegmentHomotopy
#print axioms Topo.ClassicalInputs.ProperSegmentHomotopy.refl
#print axioms Topo.ClassicalInputs.TwoEndpointInteriorMarks
#print axioms Topo.ClassicalInputs.TwoEndpointInteriorMarks.no_third_mark
#print axioms Topo.ClassicalInputs.InteriorEndpointIsotopy
#print axioms Topo.ClassicalInputs.DiskInteriorEndpointIsotopy
#print axioms Topo.ClassicalInputs.DiskInteriorEndpointIsotopy.global
#print axioms Topo.ClassicalInputs.quarter_proper_homotopy
#print axioms Topo.ClassicalInputs.quarter_homotopy
#print axioms Topo.ClassicalInputs.quarter_endpoint_crossing_excluded
#print axioms Topo.ClassicalInputs.three_mark_disk_excluded
#print axioms Topo.ClassicalInputs.quarter_isotopy
#print axioms Topo.ClassicalInputs.BoundaryEndpointIsotopy
#print axioms Topo.ClassicalInputs.MixedEndpointIsotopy
#print axioms Topo.ClassicalInputs.BasedLoopIsotopy
#print axioms Topo.ClassicalInputs.DiskBasedLoopIsotopy
#print axioms Topo.ClassicalInputs.localIsotopic_global
#print axioms Topo.DiskArc.Geometry.closedDisk_paths_homotopic
#print axioms Topo.DiskArc.Geometry.simpleCore_class_unique
#print axioms Topo.DiskArc.Geometry.simpleSpokeClass_equiv
#print axioms Topo.DiskArc.Geometry.simpleSpoke_classes_distinct
#print axioms Topo.DiskArc.TwoInterpretation.certificate_sound
#print axioms Topo.DiskArc.Chart.cone
#print axioms Topo.Budget.coneHypothesis_of_disk_charts
