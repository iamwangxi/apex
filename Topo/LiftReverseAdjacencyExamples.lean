import Topo.LiftReverseAdjacencyDictionaryBridge

/-! Sanity checks use the actual marked sphere and a homeomorphism which
PERMUTES marks, rather than only checking identity transport. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open MarkedSphere ClassicalInputs LiftForwardAdjacency

def symmetryMarking (k : Mark) : MarkingHomeomorph where
  homeo := sphereSymmetry k
  marks_image := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (symmetry_mem_marks k y).mpr hy
    · intro hx
      refine ⟨sphereSymmetry k x, (symmetry_mem_marks k x).mpr hx, ?_⟩
      exact sphereSymmetry_involutive k x

theorem symmetryMarking_labels (k j : Mark) :
    (symmetryMarking k).label j = LiftForwardAdjacency.label k j := by
  apply mark_injective
  rw [MarkingHomeomorph.label_mark]
  exact sphereSymmetry_mark k j

theorem antipodal_moves_first_mark : (symmetryMarking 3).homeo (mark 0) = mark 3 := by
  exact sphereSymmetry_mark 3 0

theorem antipodal_transported_quarter :
    (symmetryMarking 3).mapArc quarterArc
      (quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩) = oppositeQuarter := rfl

theorem antipodal_transported_endpoints :
    ((symmetryMarking 3).mapArc quarterArc
      (quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩)).ends = {3, 4} := by
  rw [antipodal_transported_quarter]
  change endpoints (sphereSymmetry 3 '' Set.range quarterParam) = _
  rw [(symmetrySegment 3 quarterWitness).endpoints]
  rfl

theorem actual_zero_pair :
    ¬ quarterArc.Loop ∧ ¬ oppositeQuarter.Loop ∧
      Disjoint quarterArc.1 oppositeQuarter.1 ∧
      Disjoint quarterArc.ends oppositeQuarter.ends ∧
      quarterArc.ends ≠ oppositeQuarter.ends :=
  ⟨quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩,
    oppositeQuarter.nonloop_iff_segment.mpr ⟨symmetrySegment 3 quarterWitness⟩,
    opposite_pair_disjoint, opposite_pair_no_shared, opposite_pair_endpoints_ne⟩

theorem one_common_transport_example :
    Disjoint
      ((symmetryMarking 3).mapArc quarterArc terminal_pair_nonloop.1).interior
      ((symmetryMarking 3).mapArc secondQuarter terminal_pair_nonloop.2).interior ∧
    ((symmetryMarking 3).mapArc quarterArc terminal_pair_nonloop.1).ends ≠
      ((symmetryMarking 3).mapArc secondQuarter terminal_pair_nonloop.2).ends :=
  ⟨(symmetryMarking 3).mapArc_interiors_disjoint _ _ _ _ terminal_pair_disjoint_interiors,
    (symmetryMarking 3).mapArc_endpoints_ne _ _ _ _ terminal_pair_distinct_endpoints⟩

end Topo.LiftReverseAdjacency
