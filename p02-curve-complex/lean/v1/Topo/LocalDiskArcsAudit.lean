import Topo.LocalDiskArcs

set_option pp.proofs false

#print Topo.DiskArc.OneArc
#print Topo.DiskArc.TwoArc
#print Topo.DiskArc.RepDisjoint
#print Topo.DiskArc.TwoInterpretation
#print Topo.DiskArc.Incidence
#print Topo.DiskArc.Chart
#print Topo.Budget.FaceChart
#print Topo.BadFiltration.endpoint_goodLink_flag
#print Topo.DiskArc.Chart.cone
#print Topo.Budget.coneHypothesis_of_disk_charts
#print Topo.DiskArc.Geometry.SimpleSpoke
#print Topo.DiskArc.Geometry.simpleSpokeSetoid
#print Topo.DiskArc.Geometry.puncturedDisk_class_equiv
#print Topo.DiskArc.Geometry.simpleSpokeClass_equiv
#print Topo.DiskArc.Geometry.simpleCore_class_unique
#print Topo.DiskArc.Geometry.simpleSpoke_core_disjoint

#print axioms Topo.DiskArc.trivial_word
#print axioms Topo.DiskArc.one_unique
#print axioms Topo.DiskArc.inner_unique
#print axioms Topo.DiskArc.winding_injective
#print axioms Topo.DiskArc.windingArc_injective
#print axioms Topo.DiskArc.spoke_infinite
#print axioms Topo.DiskArc.classEquiv
#print axioms Topo.DiskArc.representatives_same_class_iff
#print axioms Topo.DiskArc.transport_mul
#print axioms Topo.DiskArc.core_transport
#print axioms Topo.DiskArc.reverseMarks_core
#print axioms Topo.DiskArc.repDisjoint_transport
#print axioms Topo.DiskArc.TwoInterpretation.rep_certificate_sound
#print axioms Topo.DiskArc.TwoInterpretation.certificate_sound
#print axioms Topo.DiskArc.TwoInterpretation.core_avoids
#print axioms Topo.DiskArc.TwoInterpretation.winding_classes_distinct
#print axioms Topo.DiskArc.core_disjoint_rep
#print axioms Topo.DiskArc.core_spoke_compatible
#print axioms Topo.DiskArc.one_lemma106
#print axioms Topo.DiskArc.two_lemma106
#print axioms Topo.DiskArc.twoCompatible_ends_ne
#print axioms Topo.DiskArc.two_winding_example
#print axioms Topo.DiskArc.quotient_winding_example
#print axioms Topo.DiskArc.clean_excludes_boundary_pair
#print axioms Topo.DiskArc.clean_has_interior_endpoint
#print axioms Topo.Budget.Map.goodFace_excludes_boundary_arc
#print axioms Topo.Budget.Map.goodFace_boundary_nonempty
#print axioms Topo.Complex.coneVertex_of_flag
#print axioms Topo.BadFiltration.endpoint_goodLink_flag
#print axioms Topo.DiskArc.local_cone
#print axioms Topo.DiskArc.certified_local_cone
#print axioms Topo.DiskArc.Chart.interior_endpoint
#print axioms Topo.DiskArc.Chart.local_edge
#print axioms Topo.DiskArc.Chart.other_face_edge
#print axioms Topo.DiskArc.Chart.cone
#print axioms Topo.DiskArc.Chart.contractible
#print axioms Topo.Budget.coneHypothesis_of_disk_charts
#print axioms Topo.DiskArc.Geometry.continuous_baseSpoke
#print axioms Topo.DiskArc.Geometry.baseSpoke_injective
#print axioms Topo.DiskArc.Geometry.baseSpoke_embedding
#print axioms Topo.DiskArc.Geometry.baseCore_embedding
#print axioms Topo.DiskArc.Geometry.core_spoke_disjoint
#print axioms Topo.DiskArc.Geometry.core_in_open_disc
#print axioms Topo.DiskArc.Geometry.spoke_in_open_disc
#print axioms Topo.DiskArc.Geometry.transported_disjoint
#print axioms Topo.DiskArc.Geometry.radialTwist_add
#print axioms Topo.DiskArc.Geometry.twistHomeomorph
#print axioms Topo.DiskArc.Geometry.radialTwist_outer
#print axioms Topo.DiskArc.Geometry.fullTwist_inner
#print axioms Topo.DiskArc.Geometry.twistedSpoke_embedding
#print axioms Topo.DiskArc.Geometry.twistedSpoke_in_open_disc
#print axioms Topo.DiskArc.Geometry.fixedCore_twistedSpoke_disjoint
#print axioms Topo.DiskArc.Geometry.exp_logLift
#print axioms Topo.DiskArc.Geometry.windingCurve_not_homotopic
#print axioms Topo.DiskArc.Geometry.geometric_homotopy_classes_injective
#print axioms Topo.DiskArc.Geometry.geometric_homotopy_classes_infinite
#print axioms Topo.DiskArc.Geometry.radialSpoke_embedding
#print axioms Topo.DiskArc.Geometry.radialCore_spoke_disjoint
#print axioms Topo.DiskArc.Geometry.radial_two_spokes_sanity
#print axioms Topo.DiskArc.Geometry.closedDisk_class_unique
#print axioms Topo.DiskArc.Geometry.puncturedPlane_path_normalform
#print axioms Topo.DiskArc.Geometry.puncturedPlane_class_equiv
#print axioms Topo.DiskArc.Geometry.puncturedDisk_path_normalform
#print axioms Topo.DiskArc.Geometry.puncturedDisk_class_equiv
#print axioms Topo.DiskArc.Geometry.simpleSpokeClass_equiv
#print axioms Topo.DiskArc.Geometry.simpleSpokeWord_equiv
#print axioms Topo.DiskArc.Geometry.simpleSpoke_classes_distinct
#print axioms Topo.DiskArc.Geometry.simpleSpoke_classes_infinite
#print axioms Topo.DiskArc.Geometry.simpleCore_class_unique
#print axioms Topo.DiskArc.Geometry.simpleSpoke_core_disjoint
#print axioms Topo.DiskArc.Geometry.starSpoke_embedding
#print axioms Topo.DiskArc.Geometry.starSpoke_in_open_disc
#print axioms Topo.DiskArc.Geometry.starSpokes_disjoint
#print axioms Topo.DiskArc.Examples.model_chart_cone
#print axioms Topo.DiskArc.Examples.model_chart_contractible
#print axioms Topo.DiskArc.Examples.concrete_winding_sanity
#print axioms Topo.DiskArc.Examples.endpoint_merging_invalid
#print axioms Topo.DiskArc.Examples.same_core_class
#print axioms Topo.DiskArc.Examples.different_spoke_classes
