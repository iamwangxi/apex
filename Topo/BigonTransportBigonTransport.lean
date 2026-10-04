import Topo.BigonTransportLocalChecks

/-! Transport of a genuine disk patch and empty bigon under fixed-mark
coordinates. This proves no PL straightening or local cancellation. -/

noncomputable section
open Set Topology

namespace Topo.BigonTransport
open MarkedSphere ClassicalInputs

def imageRestriction (h : Space ≃ₜ Space) (D : Set Space) : D ≃ₜ h '' D :=
  h.subtype (fun x ↦ ⟨fun hx ↦ ⟨x, hx, rfl⟩,
    fun ⟨_y, hy, he⟩ ↦ h.injective he ▸ hy⟩)

def mapDiskPatch {D : Set Space} (P : DiskPatch D) (h : Space ≃ₜ Space) :
    DiskPatch (h '' D) where
  closed := h.isClosedMap _ P.closed
  chart := P.chart.trans (imageRestriction h D)
  inside := by
    calc
      Subtype.val '' ((P.chart.trans (imageRestriction h D)) '' discInside) =
          h '' (Subtype.val '' (P.chart '' discInside)) := by
            simp only [Set.image_image]
            rfl
      _ = interior (h '' D) := by rw [P.inside, h.image_interior]
  boundary := by
    calc
      Subtype.val '' ((P.chart.trans (imageRestriction h D)) '' discBoundary) =
          h '' (Subtype.val '' (P.chart '' discBoundary)) := by
            simp only [Set.image_image]
            rfl
      _ = frontier (h '' D) := by rw [P.boundary, h.image_frontier]

theorem image_marks (h : FixedHomeomorph) : h.1 '' marks = marks := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h.mem_marks y).mpr hy
  · rintro ⟨i, rfl⟩
    exact ⟨mark i, Set.mem_range_self i, h.2 i⟩

/-- The precise same bigon is transported, including its crossing corner
and its possible marked corner. -/
def mapEmptyBigon {a b : Arc} (W : EmptyBigon a b) (h : FixedHomeomorph) :
    EmptyBigon (a.map h) (b.map h) where
  carrier := h.1 '' W.carrier
  patch := mapDiskPatch W.patch h.1
  left := ⟨h.1 ∘ W.left, h.1.continuous.comp W.left.continuous⟩
  right := ⟨h.1 ∘ W.right, h.1.continuous.comp W.right.continuous⟩
  left_embedding := h.1.injective.comp W.left_embedding
  right_embedding := h.1.injective.comp W.right_embedding
  start := congrArg h.1 W.start
  finish := congrArg h.1 W.finish
  left_on := by
    rintro x ⟨t, rfl⟩
    exact ⟨W.left t, W.left_on (Set.mem_range_self t), rfl⟩
  right_on := by
    rintro x ⟨t, rfl⟩
    exact ⟨W.right t, W.right_on (Set.mem_range_self t), rfl⟩
  meet := by
    change Set.range (h.1 ∘ W.left) ∩ Set.range (h.1 ∘ W.right) = _
    rw [Set.range_comp, Set.range_comp, ← Set.image_inter h.1.injective, W.meet]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  boundary := by
    rw [← h.1.image_frontier, W.boundary, Set.image_union]
    change h.1 '' Set.range W.left ∪ h.1 '' Set.range W.right =
      Set.range (h.1 ∘ W.left) ∪ Set.range (h.1 ∘ W.right)
    rw [Set.range_comp, Set.range_comp]
  empty_inside := by
    change Disjoint (interior (h.1 '' W.carrier))
      ((h.1 '' a.1) ∪ (h.1 '' b.1) ∪ marks)
    rw [← h.1.image_interior, ← image_marks h, ← Set.image_union, ← Set.image_union]
    exact Set.disjoint_image_of_injective h.1.injective W.empty_inside
  boundary_marks := by
    rintro x ⟨⟨y, hy, rfl⟩, hm⟩
    have hc := W.boundary_marks ⟨hy, (h.mem_marks y).mp hm⟩
    rcases hc with hs | he
    · exact Or.inl (congrArg h.1 hs)
    · exact Or.inr (congrArg h.1 he)
  crossing_corner := by
    rw [mapped_crossing_set]
    exact ⟨W.left 0, W.crossing_corner, rfl⟩

/-- The required support neighborhood and its exact marking restriction
survive the coordinate change. -/
theorem map_surgery_neighborhood {a b : Arc} (W : EmptyBigon a b)
    (h : FixedHomeomorph) (U : Set Space) (hU : IsOpen U)
    (hWU : W.carrier ⊆ U) (hmarks : U ∩ marks ⊆ {W.left 0, W.left 1}) :
    IsOpen (h.1 '' U) ∧ (mapEmptyBigon W h).carrier ⊆ h.1 '' U ∧
      (h.1 '' U) ∩ marks ⊆ {(mapEmptyBigon W h).left 0,
        (mapEmptyBigon W h).left 1} := by
  refine ⟨h.1.isOpenMap _ hU, Set.image_mono hWU, ?_⟩
  rintro x ⟨⟨y, hy, rfl⟩, hm⟩
  have hc := hmarks ⟨hy, (h.mem_marks y).mp hm⟩
  rcases hc with hs | he
  · exact Or.inl (congrArg h.1 hs)
  · exact Or.inr (congrArg h.1 he)

end Topo.BigonTransport
