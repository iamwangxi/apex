import Topo.ArcCrossingControl
import Topo.ArcFiniteRealization
import Topo.ArcCrossingMeasure
import Topo.SphereArcRealization
import Topo.SphereGoodLinkFlag
import Topo.SphereArcLocalization

/-! Exhaustive audit of every declaration in all six RealArcFlagness proof modules. -/

#print axioms Topo.ClassicalInputs.Arc.map_symm
#print axioms Topo.ClassicalInputs.ArcSystem.append
#print axioms Topo.ClassicalInputs.ArcSystem.append._proof_1
#print axioms Topo.ClassicalInputs.ArcSystem.append._proof_2
#print axioms Topo.ClassicalInputs.ArcSystem.append.eq_1
#print axioms Topo.ClassicalInputs.ArcSystem.crossing_descent
#print axioms Topo.ClassicalInputs.ArcSystem.disjoin
#print axioms Topo.ClassicalInputs.ArcSystem.disjoin_essential
#print axioms Topo.ClassicalInputs.ArcSystem.geometric_crossing_descent
#print axioms Topo.ClassicalInputs.ArcSystem.mk.congr_simp
#print axioms Topo.ClassicalInputs.ArcSystem.remove_crossings
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings.eq_1
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_ncard
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_ncard._simp_1_1
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_ncard._simp_1_2
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_zero_iff
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_zero_iff._simp_1_2
#print axioms Topo.ClassicalInputs.ArcSystem.totalCrossings_eq_zero_iff._simp_1_3
#print axioms Topo.ClassicalInputs.BigonSurgeryWithSpectators
#print axioms Topo.ClassicalInputs.BigonSurgeryWithSpectators.toCancellation
#print axioms Topo.ClassicalInputs.BigonSurgeryWithSpectators.toCancellation.match_1_1
#print axioms Topo.ClassicalInputs.BigonSurgeryWithSpectators.toCancellation.match_1_3
#print axioms Topo.ClassicalInputs.CrossesAt.map
#print axioms Topo.ClassicalInputs.CrossesAt.symm
#print axioms Topo.ClassicalInputs.CrossingEmbeds
#print axioms Topo.ClassicalInputs.CrossingEmbeds.count_le
#print axioms Topo.ClassicalInputs.Disjointable
#print axioms Topo.ClassicalInputs.Disjointable.change_left
#print axioms Topo.ClassicalInputs.EmptyBigon.surgery_neighborhood
#print axioms Topo.ClassicalInputs.FiniteCrossings.eq_1
#print axioms Topo.ClassicalInputs.FiniteCrossings.map
#print axioms Topo.ClassicalInputs.FiniteCrossings.symm
#print axioms Topo.ClassicalInputs.crossingCount
#print axioms Topo.ClassicalInputs.crossingCount.eq_1
#print axioms Topo.ClassicalInputs.crossingCount_eq_zero_iff
#print axioms Topo.ClassicalInputs.disjointable_of_classes
#print axioms Topo.ClassicalInputs.graph_general_position
#print axioms Topo.ClassicalInputs.realize_finset_relative
#print axioms Topo.ClassicalInputs.tame_arc
#print axioms Topo.MarkedSphere.Arc.interior.eq_1
#print axioms Topo.MarkedSphere.Arc.interior_connected
#print axioms Topo.MarkedSphere.CircleWitness.interior_image
#print axioms Topo.MarkedSphere.LinkVertices
#print axioms Topo.MarkedSphere.SegmentWitness.interior_image
#print axioms Topo.MarkedSphere.X
#print axioms Topo.MarkedSphere.X._proof_1
#print axioms Topo.MarkedSphere.X._proof_2
#print axioms Topo.MarkedSphere.X_flag
#print axioms Topo.MarkedSphere.X_flagDisk
#print axioms Topo.MarkedSphere.arcComplex_flag
#print axioms Topo.MarkedSphere.arcComplex_flagDisk
#print axioms Topo.MarkedSphere.arc_in_single_complementary_component
#print axioms Topo.MarkedSphere.goodLink_empty_eq_X
#print axioms Topo.MarkedSphere.goodLink_eq_full
#print axioms Topo.MarkedSphere.goodLink_flag
#print axioms Topo.MarkedSphere.goodLink_flagDisk
#print axioms Topo.MarkedSphere.goodLink_subset_stage_zero
#print axioms Topo.MarkedSphere.instDecidableEqVertex
#print axioms Topo.MarkedSphere.instDecidableEqVertex_1
#print axioms Topo.MarkedSphere.interior_subset_graph_compl
#print axioms Topo.MarkedSphere.isFace_iff_pairwise
#print axioms Topo.MarkedSphere.linkVertex_iff_relative_rep
#print axioms Topo.MarkedSphere.linkVertex_in_single_face
#print axioms Topo.MarkedSphere.mem_X
#print axioms Topo.MarkedSphere.mem_X._simp_1
#print axioms Topo.MarkedSphere.mem_goodLink_iff_X
#print axioms Topo.MarkedSphere.obstacles
#print axioms Topo.MarkedSphere.obstacles._proof_1
#print axioms Topo.MarkedSphere.obstacles._proof_2
#print axioms Topo.MarkedSphere.obstacles.eq_1
#print axioms Topo.MarkedSphere.obstacles_graph
#print axioms Topo.MarkedSphere.relative_realization
#print axioms Topo.MarkedSphere.relative_realization_face
#print axioms Topo.MarkedSphere.simultaneous_realization
#print axioms Topo.MarkedSphere.simultaneous_realization.match_1_1
#print axioms Topo.MarkedSphere.simultaneous_realization.match_1_3
#print axioms Topo.MarkedSphere.stage_zero_eq_X
