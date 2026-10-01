import Topo.CurvePairCoordinates

/-! Transport by sphere homeomorphisms preserving the marking SET.  MC may
permute branch values, so the old pointwise-fixed Arc.map is insufficient. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open MarkedSphere

structure MarkingHomeomorph where
  homeo : Space ≃ₜ Space
  marks_image : homeo '' marks = marks

namespace MarkingHomeomorph

theorem mem_marks (h : MarkingHomeomorph) (x : Space) :
    h.homeo x ∈ marks ↔ x ∈ marks := by
  constructor
  · intro hx
    rw [← h.marks_image] at hx
    obtain ⟨y, hy, he⟩ := hx
    exact h.homeo.injective he ▸ hy
  · intro hx
    rw [← h.marks_image]
    exact ⟨x, hx, rfl⟩

def label (h : MarkingHomeomorph) (i : Mark) : Mark :=
  Classical.choose ((h.mem_marks (mark i)).mpr ⟨i, rfl⟩)

@[simp] theorem label_mark (h : MarkingHomeomorph) (i : Mark) :
    mark (h.label i) = h.homeo (mark i) :=
  Classical.choose_spec ((h.mem_marks (mark i)).mpr ⟨i, rfl⟩)

theorem label_bijective (h : MarkingHomeomorph) : Function.Bijective h.label := by
  constructor
  · intro i j he
    apply mark_injective
    apply h.homeo.injective
    rw [← h.label_mark, ← h.label_mark, he]
  · intro j
    have hm : h.homeo.symm (mark j) ∈ marks := by
      apply (h.mem_marks _).mp
      simp [marks]
    obtain ⟨i, hi⟩ := hm
    refine ⟨i, mark_injective ?_⟩
    rw [h.label_mark, hi]
    simp

def permutation (h : MarkingHomeomorph) : Mark ≃ Mark :=
  Equiv.ofBijective h.label h.label_bijective

def mapSegment (h : MarkingHomeomorph) {Z : Set Space} (w : SegmentWitness Z) :
    SegmentWitness (h.homeo '' Z) where
  first := h.label w.first
  last := h.label w.last
  distinct := fun he ↦ w.distinct (h.label_bijective.1 he)
  param := h.homeo ∘ w.param
  continuous := h.homeo.continuous.comp w.continuous
  injective := h.homeo.injective.comp w.injective
  image := by rw [Set.range_comp, w.image]
  start := by change h.homeo (w.param 0) = _; rw [w.start, h.label_mark]
  finish := by change h.homeo (w.param 1) = _; rw [w.finish, h.label_mark]
  avoids t h0 h1 hm := w.avoids t h0 h1 ((h.mem_marks _).mp hm)

/-- The actual image carrier, with an actual closed-interval embedding.
No choice of endpoint order is asserted to be canonical. -/
def mapArc (h : MarkingHomeomorph) (a : Arc) (hna : ¬ a.Loop) : Arc :=
  ⟨h.homeo '' a.1, Or.inl ⟨h.mapSegment (Classical.choice
    (a.nonloop_iff_segment.mp hna))⟩⟩

theorem mapArc_nonloop (h : MarkingHomeomorph) (a : Arc) (hna : ¬ a.Loop) :
    ¬ (h.mapArc a hna).Loop :=
  (h.mapArc a hna).nonloop_iff_segment.mpr
    ⟨h.mapSegment (Classical.choice (a.nonloop_iff_segment.mp hna))⟩

theorem endpoints_image (h : MarkingHomeomorph) (Z : Set Space) :
    endpoints (h.homeo '' Z) = (endpoints Z).map h.permutation.toEmbedding := by
  ext j
  simp only [mem_endpoints, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    refine ⟨h.permutation.symm j, ?_, by simp⟩
    have hi : h.homeo (mark (h.permutation.symm j)) = mark j := by
      rw [← h.label_mark]
      exact congrArg mark (h.permutation.apply_symm_apply j)
    exact h.homeo.injective (he.trans hi.symm) ▸ hx
  · rintro ⟨i, hi, hij⟩
    refine ⟨mark i, hi, ?_⟩
    rw [← h.label_mark]
    exact congrArg mark hij

theorem mapArc_endpoints_ne (h : MarkingHomeomorph) (a b : Arc)
    (hna : ¬ a.Loop) (hnb : ¬ b.Loop) (he : a.ends ≠ b.ends) :
    (h.mapArc a hna).ends ≠ (h.mapArc b hnb).ends := by
  change endpoints (h.homeo '' a.1) ≠ endpoints (h.homeo '' b.1)
  rw [h.endpoints_image, h.endpoints_image]
  exact fun hh ↦ he (Finset.map_injective h.permutation.toEmbedding hh)

theorem mapArc_interior (h : MarkingHomeomorph) (a : Arc) (hna : ¬ a.Loop) :
    (h.mapArc a hna).interior = h.homeo '' a.interior := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨y, hy, rfl⟩, hm⟩
    exact ⟨y, ⟨hy, fun hmy ↦ hm ((h.mem_marks y).mpr hmy)⟩, rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, fun hm ↦ hy.2 ((h.mem_marks y).mp hm)⟩

theorem mapArc_interiors_disjoint (h : MarkingHomeomorph) (a b : Arc)
    (hna : ¬ a.Loop) (hnb : ¬ b.Loop) (hd : Disjoint a.interior b.interior) :
    Disjoint (h.mapArc a hna).interior (h.mapArc b hnb).interior := by
  rw [h.mapArc_interior, h.mapArc_interior]
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  exact Set.disjoint_left.mp hd hy (h.homeo.injective (hzx.trans hyx.symm) ▸ hz)

end MarkingHomeomorph
end Topo.LiftReverseAdjacency
