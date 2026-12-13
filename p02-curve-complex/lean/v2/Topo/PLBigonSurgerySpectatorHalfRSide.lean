import Topo.PLBigonSurgerySpectatorHalfSource

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem outer_tail_meets_a {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) {τ : unitInterval}
    (hτ : twoThirds ≤ τ) (ha : outerArc F τ ∈ a.1) :
    outerArc F τ = realSegArc F 0 := by
  have hx : outerArc F τ ∈ a.1 ∩ closure (F '' pacRegion) :=
    ⟨ha, outerArc_mem_closure hF τ⟩
  rw [a_inter_pac hF.inj hF.a_axis, ← realSegArc_range] at hx
  obtain ⟨s, hs⟩ := hx
  have hn : ‖(realSegPt s).1‖ = pmR := by
    rw [hF.inj hs, outerPt_val, outerC_norm]
  have hend : s = 0 ∨ s = 1 := by
    by_cases h0 : s = 0
    · exact Or.inl h0
    by_cases h1 : s = 1
    · exact Or.inr h1
    have hlt := realSegPt_norm_lt
      (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0))
      (lt_of_le_of_ne unitInterval.le_one' h1)
    exact False.elim (hlt.ne hn)
  rcases hend with h | h
  · rw [h] at hs; exact hs.symm
  · rw [h, ← outerArc_zero] at hs
    have ht0 : τ = 0 := (outerArc_injective hF.inj hs).symm
    have hτ' : (2 / 3 : ℝ) ≤ (τ : ℝ) := hτ
    rw [ht0] at hτ'
    norm_num at hτ'

theorem half_middle_mem_frontier {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} {E : Set Space} (hF : CornerChart W F)
    (hE : E = W.carrier ∪ closure (F '' pacRegion))
    (hEi : interior E = interior W.carrier ∪ interior (closure (F '' pacRegion)) ∪
      (Set.range (cornerArc F) \ {cornerArc F 0, cornerArc F 1}))
    {r : unitInterval} (hr : W.right r = outerArc F 1)
    (hqF : W.right 1 ∉ Set.range F) (u : unitInterval) :
    W.right (affI r 1 u) ∈ frontier E := by
  let x := W.right (affI r 1 u)
  have hxR : x ∈ Set.range W.right := Set.mem_range_self _
  have hxW : x ∈ W.carrier := right_subset_carrier W hxR
  have hxfr : x ∈ frontier W.carrier := by rw [W.boundary]; exact Or.inr hxR
  have hc : x ∈ Set.range (cornerArc F) → x = cornerArc F 1 := by
    intro hx
    have hp := right_corner_param hF hr hqF u hx
    change W.right (affI r 1 u) = _
    rw [hp, hr, cornerArc_one_eq_outerArc_one]
  have hn : x ∉ interior (closure (F '' pacRegion)) := by
    intro hx
    have hmem : x ∈ Set.range (cornerArc F) := hF.K_inter_W ▸ ⟨interior_subset hx, hxW⟩
    have hfr : cornerArc F 1 ∈ frontier (closure (F '' pacRegion)) := by
      rw [hF.frontier_K, cornerArc_one_eq_outerArc_one]
      exact Or.inr ⟨1, rfl⟩
    exact hfr.2 (hc hmem ▸ hx)
  have hEc : IsClosed E := by rw [hE]; exact W.patch.closed.union isClosed_closure
  rw [hEc.frontier_eq]
  refine ⟨?_, ?_⟩
  · rw [hE]; exact Or.inl hxW
  · rw [hEi]
    rintro ((h | h) | h)
    · exact hxfr.2 h
    · exact hn h
    · exact h.2 (Or.inr (hc h.1))

theorem half_rside_arc (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b)
    {F : C(GenusTwo.Disk, Space)} {E T : Set Space} (hF : CornerChart W F)
    (hqF : W.left 1 ∉ Set.range F)
    (hE : E = W.carrier ∪ closure (F '' pacRegion))
    (hEi : interior E = interior W.carrier ∪ interior (closure (F '' pacRegion)) ∪
      (Set.range (cornerArc F) \ {cornerArc F 0, cornerArc F 1}))
    (hoFr : ∀ τ, outerArc F τ ∈ frontier E)
    (hRT : Set.range W.right ⊆ T) (hFT : Set.range F ⊆ T) :
    ∃ θ : C(unitInterval, Space), Function.Injective θ ∧ Set.range θ ⊆ frontier E ∧
      θ 0 = realSegArc F 0 ∧ θ 1 = W.left 1 ∧ Set.range θ ⊆ T ∧
      Set.range θ ⊆ Set.range F ∪ Set.range W.right ∧
      (∀ x ∈ Set.range θ, x ∈ a.1 → x = realSegArc F 0 ∨ x = W.left 1) ∧
      (∀ x ∈ Set.range θ, x ≠ W.left 1 → x ∉ closure (b.1 \ E)) := by
  obtain ⟨r, hr⟩ := outerArc_one_mem_right hF
  have hrI := right_outer_param_interior hF hr
  let f : C(unitInterval, Space) :=
    ⟨fun u ↦ outerArc F (affI twoThirds 1 u),
      (outerArc F).continuous.comp (affI_continuous twoThirds 1)⟩
  let g : C(unitInterval, Space) :=
    ⟨fun u ↦ W.right (affI r 1 u), W.right.continuous.comp (affI_continuous r 1)⟩
  have hf0 : f 0 = realSegArc F 0 := by
    change outerArc F (affI twoThirds 1 0) = _; rw [affI_zero, outerArc_twoThirds]
  have hf1 : f 1 = outerArc F 1 := by
    change outerArc F (affI twoThirds 1 1) = _; rw [affI_one]
  have hg0 : g 0 = f 1 := by
    change W.right (affI r 1 0) = _; rw [affI_zero, hr, hf1]
  have hg1 : g 1 = W.left 1 := by
    change W.right (affI r 1 1) = _; rw [affI_one, ← W.finish]
  have hτ : ∀ u : unitInterval, twoThirds ≤ affI twoThirds 1 u :=
    fun u ↦ (affI_mem_Icc twoThirds_lt_one.le u).1
  have hfg : Set.range f ∩ Set.range g = {f 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
      have hR : f s ∈ Set.range W.right := ⟨affI r 1 u, hu⟩
      exact (outer_tail_meets_right hF (hτ s) hR).trans hf1.symm
    · rintro x (rfl : x = f 1)
      exact ⟨⟨1, rfl⟩, ⟨0, hg0⟩⟩
  have hfi : Function.Injective f :=
    (outerArc_injective hF.inj).comp (affI_injective twoThirds_lt_one)
  have hgi : Function.Injective g := W.right_embedding.comp (affI_injective hrI.2)
  obtain ⟨θ, hi, h0, h1, hθ⟩ := concat_arc (f := f) (g := g) hfi hgi hg0.symm hfg
  have hKE : closure (F '' pacRegion) ⊆ E := by rw [hE]; exact Set.subset_union_right
  have hRE : Set.range W.right ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inl (right_subset_carrier W hx)
  refine ⟨θ, hi, ?_, h0.trans hf0, h1.trans hg1, ?_, ?_, ?_, ?_⟩
  · rw [hθ]
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact hoFr _
    · exact half_middle_mem_frontier hF hE hEi hr (W.finish ▸ hqF) u
  · rw [hθ]
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact hFT (outerArc_mem_range F _)
    · exact hRT ⟨_, rfl⟩
  · rw [hθ]
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · exact Or.inl (outerArc_mem_range F _)
    · exact Or.inr ⟨_, rfl⟩
  · intro x hx hxa
    rw [hθ] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inl (outer_tail_meets_a hF (hτ u) hxa)
    · have hx : g u ∈ a.1 ∩ Set.range W.right := ⟨hxa, ⟨_, rfl⟩⟩
      rw [right_meets_a_only_at_corners hJ hab W] at hx
      rcases hx with hx0 | hx1
      · have he : affI r 1 u = 0 := W.right_embedding (hx0.trans W.start)
        have hge := (affI_mem_Icc hrI.2.le u).1
        rw [he] at hge
        exact False.elim ((not_le.mpr hrI.1) hge)
      · exact Or.inr hx1
  · intro x hx hxq
    apply not_mem_closure_of_safe
    rw [hθ] at hx
    rcases hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact outer_piece_safe hJ hF hKE hRE (hτ u)
    · have ht0 : 0 < affI r 1 u := hrI.1.trans_le (affI_mem_Icc hrI.2.le u).1
      have ht1 : affI r 1 u < 1 := by
        apply lt_of_le_of_ne unitInterval.le_one'
        intro h
        apply hxq
        change W.right (affI r 1 u) = W.left 1
        rw [h, ← W.finish]
      obtain ⟨N, hN, hxN, hNb⟩ := local_arc_nbhd b W.right_embedding W.right_on ht0 ht1
      exact ⟨N, hN, hxN, fun y hy ↦ hRE (hNb ⟨hy.2, hy.1⟩)⟩

end Topo.PLBigonSurgery.G2
