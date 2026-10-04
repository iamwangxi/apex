import Topo.PLBigonSurgeryDiskReplacement
import Mathlib.Topology.MetricSpace.Thickening

/-! Genuine closed-side and corner checks for an ordinary internal bigon. -/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem right_subset_carrier {a b : Arc} (W : EmptyBigon a b) :
    Set.range W.right ⊆ W.carrier := by
  intro x hx
  have hf : x ∈ frontier W.carrier := W.boundary ▸ Or.inr hx
  simpa only [W.patch.closed.closure_eq] using frontier_subset_closure hf

theorem left_subset_carrier {a b : Arc} (W : EmptyBigon a b) :
    Set.range W.left ⊆ W.carrier := by
  intro x hx
  have hf : x ∈ frontier W.carrier := W.boundary ▸ Or.inl hx
  simpa only [W.patch.closed.closure_eq] using frontier_subset_closure hf

theorem interiorBigon_second_corner {a b : Arc} (W : EmptyBigon a b)
    (hW : InteriorBigon W) : W.left 1 ∈ a.interior ∩ b.interior := by
  refine ⟨⟨W.left_on (Set.mem_range_self 1), hW.2.1⟩, ?_⟩
  exact ⟨W.finish ▸ W.right_on (Set.mem_range_self 1), hW.2.1⟩

theorem interiorBigon_neighborhood_unmarked {a b : Arc} (W : EmptyBigon a b)
    (hW : InteriorBigon W) {U : Set Space}
    (hm : U ∩ marks ⊆ {W.left 0, W.left 1}) : Disjoint U marks := by
  apply Set.disjoint_left.mpr
  intro x hx hxm
  rcases hm ⟨hx, hxm⟩ with h | h
  · exact hW.1 (h ▸ hxm)
  · exact hW.2.1 (h ▸ hxm)

theorem interiorBigon_two_crossings {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) (hW : InteriorBigon W) : 2 ≤ crossingCount a b := by
  have hne : W.left 0 ≠ W.left 1 :=
    fun he ↦ zero_ne_one (W.left_embedding he)
  have hsub : {W.left 0, W.left 1} ⊆ a.interior ∩ b.interior := by
    rintro x (rfl | rfl)
    · exact W.crossing_corner
    · exact interiorBigon_second_corner W hW
  have h := Set.ncard_le_ncard hsub hab.1
  simpa only [Set.ncard_pair hne, crossingCount] using h

/-- Unlike the marked-corner case, the entire closed stationary side misses
every spectator, including both corners. -/
theorem spectator_misses_closed_right {a b d : Arc} (W : EmptyBigon a b)
    (hW : InteriorBigon W) (hd : Disjoint d.interior b.interior) :
    Disjoint (Set.range W.right) d.1 := by
  apply Set.disjoint_left.mpr
  rintro x ⟨t, rfl⟩ hxd
  have hnotmark : W.right t ∉ marks := by
    by_cases ht0 : t = 0
    · simpa only [ht0, ← W.start] using hW.1
    by_cases ht1 : t = 1
    · simpa only [ht1, ← W.finish] using hW.2.1
    exact BigonTransport.right_interior_not_marked W t ht0 ht1
  exact Set.disjoint_left.mp hd ⟨hxd, hnotmark⟩
    ⟨W.right_on (Set.mem_range_self t), hnotmark⟩

/-- A uniform positive-width metric tube lies in the requested neighborhood
and avoids all spectators. A tube is not yet a one-sided embedded collar. -/
theorem right_clean_tube {E : Type} [Finite E] {a b : Arc} (W : EmptyBigon a b)
    (hW : InteriorBigon W) (c : E → Arc)
    (hc : ∀ e, Disjoint (c e).interior b.interior) {U : Set Space}
    (hU : IsOpen U) (hWU : W.carrier ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ (Set.range W.right) ⊆ U ∧
      ∀ e, Disjoint (Metric.cthickening δ (Set.range W.right)) (c e).1 := by
  let V : Set Space := U ∩ (⋃ e, (c e).1)ᶜ
  have hV : IsOpen V := hU.inter
    (isClosed_iUnion_of_finite (fun e ↦ BigonTransport.arc_isClosed (c e))).isOpen_compl
  have hRV : Set.range W.right ⊆ V := by
    intro x hx
    refine ⟨hWU (right_subset_carrier W hx), ?_⟩
    intro hxV
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxV
    exact Set.disjoint_left.mp (spectator_misses_closed_right W hW (hc e)) hx he
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_range W.right.continuous).exists_cthickening_subset_open hV hRV
  refine ⟨δ, hδ, fun x hx ↦ (hsub hx).1, ?_⟩
  intro e
  exact Set.disjoint_left.mpr (fun x hx hc ↦ (hsub hx).2 (Set.mem_iUnion.mpr ⟨e, hc⟩))

end Topo.PLBigonSurgery
