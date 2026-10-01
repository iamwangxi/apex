import Topo.BranchedArcLiftCoverTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Literal full-preimage statements obtainable without a curve dictionary. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs SurfaceCurves

/-- A circle avoiding the six points, with a specified Jordan decomposition
whose two open sides each contain exactly three labelled points. This is
DOWNSTAIRS data only; it says nothing about the preimage. -/
structure ThreeThreeCircle (Z : Set MarkedSphere.Space) where
  circle : SurfaceCurves.CircleWitness Z
  avoids : Disjoint Z MarkedSphere.marks
  sides : ClassicalInputs.JordanSides Z
  three : ∀ b, (MarkedSphere.endpoints (sides.side b)).card = 3

/-- Useful even before constructing an upstairs circle parameter. -/
theorem nonloop_has_unused_mark {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) : ∃ j, MarkedSphere.mark j ∉ Z := by
  have hc : (MarkedSphere.endpoints Z).card < (Finset.univ : Finset MarkedSphere.Mark).card := by
    rw [a.endpoints, Finset.card_pair a.distinct]
    decide
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨j, fun h ↦ hj ((MarkedSphere.mem_endpoints Z j).mpr h)⟩

theorem nonloop_preimage_connected (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) : IsConnected (C.p ⁻¹' Z) := by
  have hc : IsConnected Z := a.image ▸ isConnected_range a.continuous
  apply C.connected_preimage hc (j := a.first)
  exact a.image.le ⟨0, a.start⟩

/-- Exact nonseparation of the FULL preimage. The unused branch point forces
connectedness; the only sphere input is the frozen arc-complement theorem. -/
theorem nonloop_complement_connected (C : Cover)
    (hA : GenusTwoSphereClassical.ArcComplement) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) : IsConnected (C.p ⁻¹' Z)ᶜ := by
  obtain ⟨j, hj⟩ := nonloop_has_unused_mark a
  have hd : IsConnected Zᶜ := by
    have h := hA ⟨a.param, a.continuous⟩ a.injective
    change IsConnected (Set.range a.param)ᶜ at h
    rwa [a.image] at h
  simpa only [preimage_compl] using C.connected_preimage hd (j := j) hj

theorem nonloop_preimage_nonseparating (C : Cover)
    (hA : GenusTwoSphereClassical.ArcComplement) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) : ¬ Separates (C.p ⁻¹' Z) := by
  exact not_not.mpr (nonloop_complement_connected C hA a).isPreconnected

/-- Ramification points on an arc are exactly its two endpoints. -/
theorem nonloop_branch_labels {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (j : MarkedSphere.Mark) :
    MarkedSphere.mark j ∈ Z ↔ j = a.first ∨ j = a.last := by
  rw [← MarkedSphere.mem_endpoints, a.endpoints]
  simp

/-- The loop has only one ramification label. -/
theorem loop_branch_labels {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.CircleWitness Z) (j : MarkedSphere.Mark) :
    MarkedSphere.mark j ∈ Z ↔ j = a.base := by
  rw [← MarkedSphere.mem_endpoints, a.endpoints]
  simp

theorem loop_preimage_connected (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.CircleWitness Z) : IsConnected (C.p ⁻¹' Z) := by
  apply C.connected_preimage (a.image ▸ isConnected_range a.continuous) (j := a.base)
  exact a.image.le ⟨1, a.based⟩

/-- Both actual complementary open regions lift to connected open regions. -/
theorem threeThree_sides_connected (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) (b : Bool) : IsConnected (C.p ⁻¹' c.sides.side b) := by
  have hn : (MarkedSphere.endpoints (c.sides.side b)).Nonempty := by
    rw [← Finset.card_pos, c.three b]
    decide
  obtain ⟨j, hj⟩ := hn
  exact C.connected_preimage (c.sides.connected_side b)
    ((MarkedSphere.mem_endpoints _ _).mp hj)

/-- The lift of any Jordan circle separates, independently of monodromy.
For 3|3 both separating regions are also connected by the preceding theorem. -/
theorem jordan_preimage_separates (C : Cover) {Z : Set MarkedSphere.Space}
    (D : ClassicalInputs.JordanSides Z) : Separates (C.p ⁻¹' Z) := by
  intro hc
  have hcover : (C.p ⁻¹' Z)ᶜ ⊆ (C.p ⁻¹' D.side false) ∪ (C.p ⁻¹' D.side true) := by
    rw [← preimage_union, D.cover, preimage_compl]
  have hdis : Disjoint (C.p ⁻¹' D.side false) (C.p ⁻¹' D.side true) := D.disjoint.preimage _
  rcases hc.subset_or_subset ((D.open_side false).preimage C.p.continuous)
    ((D.open_side true).preimage C.p.continuous) hdis hcover with h | h
  · obtain ⟨x, hx⟩ := (D.connected_side true).nonempty.preimage C.surjective
    have hxc : x ∈ (C.p ⁻¹' Z)ᶜ := by
      have hxu : C.p x ∈ D.side false ∪ D.side true := Or.inr hx
      simpa only [D.cover, mem_preimage, mem_compl_iff] using hxu
    exact Set.disjoint_left.mp hdis (h hxc) hx
  · obtain ⟨x, hx⟩ := (D.connected_side false).nonempty.preimage C.surjective
    have hxc : x ∈ (C.p ⁻¹' Z)ᶜ := by
      have hxu : C.p x ∈ D.side false ∪ D.side true := Or.inl hx
      simpa only [D.cover, mem_preimage, mem_compl_iff] using hxu
    exact Set.disjoint_left.mp hdis hx (h hxc)

theorem threeThree_preimage_separates (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) : Separates (C.p ⁻¹' Z) := jordan_preimage_separates C c.sides

/-- The two connected lifted regions cover exactly the complement. -/
theorem threeThree_complement (C : Cover) {Z : Set MarkedSphere.Space}
    (c : ThreeThreeCircle Z) :
    (C.p ⁻¹' c.sides.side false) ∪ (C.p ⁻¹' c.sides.side true) = (C.p ⁻¹' Z)ᶜ := by
  rw [← preimage_union, c.sides.cover, preimage_compl]

end Topo.GenusTwoPreimages
