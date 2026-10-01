import Topo.BranchRadialNormalizationRouteScope
import Topo.BranchRadialNormalizationSquare

/-! Exact global intersection sets of interior-disjoint arcs.
Different two-point endpoint sets have at most one common endpoint. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere GenusTwoCoverInputs

theorem intersection_eq_common_endpoints (a b : Arc)
    (hd : Disjoint a.interior b.interior) :
    a.1 ∩ b.1 = mark '' ((a.ends ∩ b.ends : Finset Mark) : Set Mark) := by
  ext x
  constructor
  · intro hx
    have hm : x ∈ marks := by
      by_contra hn
      exact Set.disjoint_left.mp hd ⟨hx.1, hn⟩ ⟨hx.2, hn⟩
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, Finset.mem_inter.mpr
      ⟨(mem_endpoints _ _).mpr hx.1, (mem_endpoints _ _).mpr hx.2⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨(mem_endpoints _ _).mp (Finset.mem_inter.mp hk).1,
      (mem_endpoints _ _).mp (Finset.mem_inter.mp hk).2⟩

theorem common_endpoints_card_le_one (a b : Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (he : a.ends ≠ b.ends) : (a.ends ∩ b.ends).card ≤ 1 := by
  have hca : a.ends.card = 2 := a.ends_card.resolve_left ha
  have hcb : b.ends.card = 2 := b.ends_card.resolve_left hb
  by_contra hn
  have hc : 2 ≤ (a.ends ∩ b.ends).card := by omega
  have hsa := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    (by omega : a.ends.card ≤ (a.ends ∩ b.ends).card)
  have hsb := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by omega : b.ends.card ≤ (a.ends ∩ b.ends).card)
  exact he (hsa.symm.trans hsb)

theorem intersection_cases (a b : Arc) (ha : ¬ a.Loop) (hb : ¬ b.Loop)
    (hd : Disjoint a.interior b.interior) (he : a.ends ≠ b.ends) :
    a.1 ∩ b.1 = ∅ ∨ ∃ k : Mark, a.1 ∩ b.1 = {mark k} := by
  have hc := common_endpoints_card_le_one a b ha hb he
  have hi := intersection_eq_common_endpoints a b hd
  by_cases hn : (a.ends ∩ b.ends).Nonempty
  · obtain ⟨k, hk⟩ := hn
    have hs : a.ends ∩ b.ends = {k} := by
      apply Finset.Subset.antisymm
      · intro j hj
        exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hc) j hj k hk)
      · simpa using hk
    right
    exact ⟨k, by simpa [hs] using hi⟩
  · left
    have hs := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [hs] using hi

theorem preimages_disjoint (C : Cover) {a b : Set MarkedSphere.Space}
    (hd : a ∩ b = ∅) : Disjoint (C.p ⁻¹' a) (C.p ⁻¹' b) := by
  apply Set.disjoint_iff_inter_eq_empty.mpr
  rw [← Set.preimage_inter, hd, Set.preimage_empty]

theorem preimages_singleton (C : Cover) {a b : Set MarkedSphere.Space} {k : Mark}
    (he : a ∩ b = {mark k}) :
    ∃ w : GenusTwo.Space, C.p w = mark k ∧ (C.p ⁻¹' a ∩ C.p ⁻¹' b) = {w} := by
  obtain ⟨w, hw, _⟩ := branch_fiber_unique C k
  refine ⟨w, hw, ?_⟩
  rw [← Set.preimage_inter, he, ← hw, C.branch_preimage_singleton ⟨k, hw.symm⟩]

end Topo.LiftForwardAdjacency
