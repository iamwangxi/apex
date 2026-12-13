import Topo.BranchedArcLiftWedge
import Mathlib.Topology.Covering.Basic

/-! A bridge to Mathlib covering maps, and the elementary sheet-swap
criterion for connectedness. The 3|3 boundary-meridian relation is NOT
assumed here; it remains a separate proof obligation. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs

/-- H's actual local charts satisfy Mathlib's covering-map definition. -/
theorem Cover.isCoveringMapOn (C : Cover) : IsCoveringMapOn C.p MarkedSphere.marksᶜ := by
  intro x hx
  obtain ⟨A⟩ := C.unbranched x hx
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (show IsEvenlyCovered C.p x Bool from
      ⟨inferInstance, A.region, A.contains, A.open_region,
        A.open_region.preimage C.p.continuous, A.chart, A.projection_eq⟩)

/-- A swapping lift joins the two connected interval images. No injectivity
or surface classification is needed for this general connectedness lemma. -/
theorem circle_preimage_connected_of_swap (C : Cover)
    (a : C(Circle, Sphere)) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (GenusTwoPreimages.closeInterval t))
    (hswap : f 1 = C.deck (f 0)) : IsConnected (C.p ⁻¹' Set.range a) := by
  let d : C(unitInterval, GenusTwo.Space) := ⟨C.deck ∘ f, C.deck.continuous.comp f.continuous⟩
  have hi : (Set.range f ∩ Set.range d).Nonempty := ⟨f 1, ⟨1, rfl⟩, ⟨0, hswap.symm⟩⟩
  have he : Set.range f ∪ Set.range d = C.p ⁻¹' Set.range a := by
    ext x
    constructor
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨GenusTwoPreimages.closeInterval t, (hp t).symm⟩
      · exact ⟨GenusTwoPreimages.closeInterval t, ((deck_over C (f t)).trans (hp t)).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨t, rfl⟩ := GenusTwoPreimages.closeInterval_surjective z
      rcases (C.fibers (f t) x).mp ((hp t).trans hz) with h | h
      · exact Or.inl ⟨t, h.symm⟩
      · exact Or.inr ⟨t, h.symm⟩
  rw [← he]
  exact (isConnected_range f.continuous).union hi (isConnected_range d.continuous)

end Topo.GenusTwoCoverInputs

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

/-- Exact boundary identification of each lifted open side. -/
theorem threeThree_side_frontier (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) (b : Bool) :
    frontier (C.p ⁻¹' c.sides.side b) = C.p ⁻¹' Z := by
  rw [← C.isOpenMap.preimage_frontier_eq_frontier_preimage C.p.continuous,
    c.sides.boundary]

/-- Each lifted side closure is connected, but its genus is not asserted. -/
theorem threeThree_closed_side_connected (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) (b : Bool) :
    IsConnected (C.p ⁻¹' closure (c.sides.side b)) := by
  rw [C.isOpenMap.preimage_closure_eq_closure_preimage C.p.continuous]
  exact (threeThree_sides_connected C c b).closure

private theorem component_of_regions {X : Type*} [TopologicalSpace X]
    {F U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (hU : IsConnected U)
    (hd : Disjoint U V) (hcover : U ∪ V = F) {x : X} (hx : x ∈ U) :
    connectedComponentIn F x = U := by
  have hUF : U ⊆ F := by rw [← hcover]; exact Set.subset_union_left
  have hFC : connectedComponentIn F x ⊆ U ∪ V := by
    rw [hcover]
    exact connectedComponentIn_subset F x
  apply Set.Subset.antisymm
  · rcases isPreconnected_connectedComponentIn.subset_or_subset hu hv hd hFC with h | h
    · exact h
    · exact False.elim (Set.disjoint_left.mp hd hx (h (mem_connectedComponentIn (hUF hx))))
  · exact hU.isPreconnected.subset_connectedComponentIn hx hUF

/-- Exactly two complementary connected components, not merely two subsets. -/
theorem threeThree_component_false (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) {x : GenusTwo.Space} (hx : C.p x ∈ c.sides.side false) :
    connectedComponentIn (C.p ⁻¹' Z)ᶜ x = C.p ⁻¹' c.sides.side false :=
  component_of_regions ((c.sides.open_side false).preimage C.p.continuous)
    ((c.sides.open_side true).preimage C.p.continuous) (threeThree_sides_connected C c false)
    (c.sides.disjoint.preimage _) (threeThree_complement C c) hx

theorem threeThree_component_true (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) {x : GenusTwo.Space} (hx : C.p x ∈ c.sides.side true) :
    connectedComponentIn (C.p ⁻¹' Z)ᶜ x = C.p ⁻¹' c.sides.side true :=
  component_of_regions ((c.sides.open_side true).preimage C.p.continuous)
    ((c.sides.open_side false).preimage C.p.continuous) (threeThree_sides_connected C c true)
    (c.sides.disjoint.preimage _).symm
    ((Set.union_comm _ _).trans (threeThree_complement C c)) hx

end Topo.GenusTwoPreimages
