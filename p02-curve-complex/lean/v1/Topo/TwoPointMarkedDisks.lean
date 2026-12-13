import Topo.MarkedMappingClasses

/-! A boundary isotopy selects the two-point disk side when there are at least
five marks. The side choice and subsequent arc recovery are proved here. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere ClassicalInputs

structure TwoPointDisk (B Z : Set Space) where
  boundary : Set Space
  circle : SurfaceCurves.CircleWitness boundary
  sides : JordanSides boundary
  chosen : Bool
  arc : EmbeddedInterval Z
  core_inside : Z ⊆ sides.side chosen
  marks_exact : sides.side chosen ∩ B = {arc.param 0, arc.param 1}
  boundary_unmarked : Disjoint boundary B

theorem TwoPointDisk.marks_count {B Z : Set Space} (D : TwoPointDisk B Z) :
    (D.sides.side D.chosen ∩ B).ncard = 2 := by
  rw [D.marks_exact]
  exact Set.ncard_pair D.arc.distinct

theorem side_subset_compl {C : Set Space} (J : JordanSides C) (s : Bool) :
    J.side s ⊆ Cᶜ := by
  cases s
  · exact fun _ hx ↦ J.cover ▸ (Or.inl hx : _ ∈ J.side false ∪ J.side true)
  · exact fun _ hx ↦ J.cover ▸ (Or.inr hx : _ ∈ J.side false ∪ J.side true)

theorem sides_union {C : Set Space} (J : JordanSides C) (s : Bool) :
    J.side s ∪ J.side (!s) = Cᶜ := by
  cases s
  · exact J.cover
  · exact (Set.union_comm _ _).trans J.cover

theorem side_component {C : Set Space} (J : JordanSides C) (s : Bool)
    {x : Space} (hx : x ∈ J.side s) : connectedComponentIn Cᶜ x = J.side s := by
  cases s
  · exact component_of_two_regions (J.open_side false) (J.open_side true)
      (J.connected_side false) J.disjoint J.cover hx
  · exact component_of_two_regions (J.open_side true) (J.open_side false)
      (J.connected_side true) J.disjoint.symm
      ((Set.union_comm _ _).trans J.cover) hx

theorem image_side {C E : Set Space} (J : JordanSides C) (K : JordanSides E)
    (h : Space ≃ₜ Space) (he : h '' C = E) (s : Bool) :
    ∃ t : Bool, h '' J.side s = K.side t := by
  obtain ⟨x, hx⟩ := (J.connected_side s).nonempty
  have hxc := side_subset_compl J s hx
  have him : h '' Cᶜ = Eᶜ := by rw [h.image_compl, he]
  have hhx : h x ∈ Eᶜ := him ▸ ⟨x, hxc, rfl⟩
  have hm : h x ∈ K.side false ∪ K.side true := K.cover.symm ▸ hhx
  rcases hm with hm | hm
  · refine ⟨false, ?_⟩
    rw [← side_component J s hx, h.image_connectedComponentIn hxc, him,
      side_component K false hm]
  · refine ⟨true, ?_⟩
    rw [← side_component J s hx, h.image_connectedComponentIn hxc, him,
      side_component K true hm]

/-- Five marks exclude exchanging the two-point side with the other side. -/
theorem two_point_side_transport {B Z W : Set Space} (hcard : 5 ≤ B.ncard)
    (D : TwoPointDisk B Z) (E : TwoPointDisk B W)
    (h : Space ≃ₜ Space) (hB : h '' B = B) (he : h '' D.boundary = E.boundary) :
    h '' D.sides.side D.chosen = E.sides.side E.chosen := by
  obtain ⟨t, ht⟩ := image_side D.sides E.sides h he D.chosen
  by_cases htc : t = E.chosen
  · simpa only [htc] using ht
  · have hnot : t = !E.chosen := by
      cases hc : E.chosen <;> cases t <;> simp_all
    have him : h '' (D.sides.side D.chosen ∩ B) = E.sides.side t ∩ B := by
      rw [Set.image_inter h.injective, ht, hB]
    have hc : (E.sides.side t ∩ B).ncard = 2 := by
      rw [← him, Set.ncard_image_of_injective _ h.injective, D.marks_count]
    have hcover : (E.sides.side E.chosen ∩ B) ∪ (E.sides.side t ∩ B) = B := by
      ext x
      constructor
      · rintro (hx | hx) <;> exact hx.2
      · intro hx
        have hxc : x ∈ E.boundaryᶜ := fun hec ↦
          Set.disjoint_left.mp E.boundary_unmarked hec hx
        have hm : x ∈ E.sides.side E.chosen ∪ E.sides.side (!E.chosen) :=
          (sides_union E.sides E.chosen).symm ▸ hxc
        rw [hnot]
        rcases hm with hm | hm
        · exact Or.inl ⟨hm, hx⟩
        · exact Or.inr ⟨hm, hx⟩
    have hle := Set.ncard_union_le (E.sides.side E.chosen ∩ B) (E.sides.side t ∩ B)
    rw [hcover, E.marks_count, hc] at hle
    omega

def EmbeddedInterval.map {Z : Set Space} (a : EmbeddedInterval Z) (h : Space ≃ₜ Space) :
    EmbeddedInterval (h '' Z) where
  param := ⟨fun s ↦ h (a.param s), h.continuous.comp a.param.continuous⟩
  injective := h.injective.comp a.injective
  image := by
    change Set.range (h ∘ a.param) = h '' Z
    rw [Set.range_comp, a.image]

theorem isotopy_image_fixed {B : Set Space} (H : AmbientIsotopy B) (t : unitInterval) :
    H.slice t '' B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [H.fixed t y hy] using hy
  · intro hx
    exact ⟨x, hx, H.fixed t x hx⟩

/-- Boundary twist rigidity only needs to recover boundary circles.
The disk side and the arc are recovered by this proof, using the first stage. -/
theorem arc_recovery_of_boundary_isotopy
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    {B Z W : Set Space} (hcard : 5 ≤ B.ncard)
    (D : TwoPointDisk B Z) (E : TwoPointDisk B W)
    (hi : AmbientIsotopic B D.boundary E.boundary) :
    AmbientIsotopic B Z W := by
  obtain ⟨H, Himage⟩ := hi
  let h := H.slice 1
  have hmarks : h '' B = B := isotopy_image_fixed H 1
  have hs : h '' D.sides.side D.chosen = E.sides.side E.chosen :=
    two_point_side_transport hcard D E h hmarks Himage
  have hp : ({h (D.arc.param 0), h (D.arc.param 1)} : Set Space) =
      {E.arc.param 0, E.arc.param 1} := by
    calc
      _ = h '' {D.arc.param 0, D.arc.param 1} := (Set.image_pair _ _ _).symm
      _ = h '' (D.sides.side D.chosen ∩ B) := congrArg _ D.marks_exact.symm
      _ = (h '' D.sides.side D.chosen) ∩ (h '' B) := Set.image_inter h.injective
      _ = {E.arc.param 0, E.arc.param 1} := by rw [hs, hmarks, E.marks_exact]
  have ha : h '' Z ⊆ interior (closure (E.sides.side E.chosen)) := by
    rw [E.sides.legal_closedSide_interior]
    rw [← hs]
    exact Set.image_mono D.core_inside
  have hb : W ⊆ interior (closure (E.sides.side E.chosen)) := by
    rw [E.sides.legal_closedSide_interior]
    exact E.core_inside
  have hM : interior (closure (E.sides.side E.chosen)) ∩ B =
      {(D.arc.map h).param 0, (D.arc.map h).param 1} := by
    rw [E.sides.legal_closedSide_interior, E.marks_exact, ← hp]
    rfl
  have hlocal := two_point_disk_global_recovery hS hB
    (E.sides.legal_diskPatch E.chosen) (D.arc.map h) E.arc ha hb hM hp
  exact (show AmbientIsotopic B Z (h '' Z) from ⟨H, rfl⟩).trans hlocal

end Topo.TwoPointDiskTwist
