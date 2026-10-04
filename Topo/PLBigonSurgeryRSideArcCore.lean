import Topo.PLBigonSurgeryRSideGeometry

/-!
# The explicit R-side boundary arc

Concatenate the two upper outer corner pieces and the intervening subinterval of `W.right`.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem right_middle_mem_frontier {a b : Arc} {W : EmptyBigon a b}
    {Fp Fq : C(GenusTwo.Disk, Space)} {E : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    (hEint : interior E = interior W.carrier ∪ interior (closure (Fp '' pacRegion)) ∪
      interior (closure (Fq '' pacRegion)) ∪
      (Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1}) ∪
      (Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1}))
    {rp rq : unitInterval} (hrp : W.right rp = outerArc Fp 1)
    (hrq : W.right rq = outerArc Fq 1)
    (hqp : W.right rq ∉ Set.range Fp) (hpq : W.right rp ∉ Set.range Fq)
    (u : unitInterval) : W.right (affI rp rq u) ∈ frontier E := by
  let x := W.right (affI rp rq u)
  have hxR : x ∈ Set.range W.right := Set.mem_range_self _
  have hxW : x ∈ W.carrier := right_subset_carrier W hxR
  have hxfr : x ∈ frontier W.carrier := by rw [W.boundary]; exact Or.inr hxR
  have hcp : x ∈ Set.range (cornerArc Fp) → x = cornerArc Fp 1 := by
    intro hx
    have hp := right_corner_param hFp hrp hqp u hx
    change W.right (affI rp rq u) = _
    rw [hp, hrp, cornerArc_one_eq_outerArc_one]
  have hcq : x ∈ Set.range (cornerArc Fq) → x = cornerArc Fq 1 := by
    intro hx
    have hx' : W.right (affI rq rp (unitInterval.symm u)) ∈ Set.range (cornerArc Fq) := by
      rw [← affI_symm]; exact hx
    have hq := right_corner_param hFq hrq hpq (unitInterval.symm u) hx'
    change W.right (affI rp rq u) = _
    rw [affI_symm, hq, hrq, cornerArc_one_eq_outerArc_one]
  have hnp : x ∉ interior (closure (Fp '' pacRegion)) := by
    intro hx
    have hmem : x ∈ Set.range (cornerArc Fp) := hFp.K_inter_W ▸ ⟨interior_subset hx, hxW⟩
    have hfr : cornerArc Fp 1 ∈ frontier (closure (Fp '' pacRegion)) := by
      rw [hFp.frontier_K, cornerArc_one_eq_outerArc_one]
      exact Or.inr ⟨1, rfl⟩
    exact hfr.2 (hcp hmem ▸ hx)
  have hnq : x ∉ interior (closure (Fq '' pacRegion)) := by
    intro hx
    have hmem : x ∈ Set.range (cornerArc Fq) := hFq.K_inter_W ▸ ⟨interior_subset hx, hxW⟩
    have hfr : cornerArc Fq 1 ∈ frontier (closure (Fq '' pacRegion)) := by
      rw [hFq.frontier_K, cornerArc_one_eq_outerArc_one]
      exact Or.inr ⟨1, rfl⟩
    exact hfr.2 (hcq hmem ▸ hx)
  have hEc : IsClosed E := by
    rw [hE]; exact (W.patch.closed.union isClosed_closure).union isClosed_closure
  rw [hEc.frontier_eq]
  refine ⟨?_, ?_⟩
  · rw [hE]; exact Or.inl (Or.inl hxW)
  · rw [hEint]
    rintro ((((h | h) | h) | h) | h)
    · exact hxfr.2 h
    · exact hnp h
    · exact hnq h
    · exact h.2 (Or.inr (hcp h.1))
    · exact h.2 (Or.inr (hcq h.1))

theorem rside_arc_core (hJ : JordanSchoenflies) {a b : Arc} (W : EmptyBigon a b)
    {Fp Fq : C(GenusTwo.Disk, Space)} {E T : Set Space}
    (hFp : CornerChart W Fp) (hFq : CornerChart W Fq)
    (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    (hRT : Set.range W.right ⊆ T) (hpT : Set.range Fp ⊆ T) (hqT : Set.range Fq ⊆ T) :
    ∃ θ : C(unitInterval, Space), Function.Injective θ ∧ Set.range θ ⊆ frontier E ∧
      θ 0 = realSegArc Fp 0 ∧ θ 1 = realSegArc Fq 0 ∧ Set.range θ ⊆ T ∧
      Disjoint (Set.range θ) (closure (b.1 \ E)) := by
  have hEint := corner_data_interior hJ W hFp hFq hdisj hE
  obtain ⟨rp, hrp⟩ := outerArc_one_mem_right hFp
  obtain ⟨rq, hrq⟩ := outerArc_one_mem_right hFq
  have hqp : W.right rq ∉ Set.range Fp := by
    rw [hrq]
    intro h
    exact Set.disjoint_left.mp hdisj h (outerArc_mem_range Fq 1)
  have hpq : W.right rp ∉ Set.range Fq := by
    rw [hrp]
    intro h
    exact Set.disjoint_left.mp hdisj (outerArc_mem_range Fp 1) h
  have hpr : rp ≠ rq := fun h ↦ hqp (h ▸ hrp ▸ outerArc_mem_range Fp 1)
  let f : C(unitInterval, Space) :=
    ⟨fun u ↦ outerArc Fp (affI twoThirds 1 u),
      (outerArc Fp).continuous.comp (affI_continuous twoThirds 1)⟩
  let g : C(unitInterval, Space) :=
    ⟨fun u ↦ W.right (affI rp rq u), W.right.continuous.comp (affI_continuous rp rq)⟩
  let h : C(unitInterval, Space) :=
    ⟨fun u ↦ outerArc Fq (affI 1 twoThirds u),
      (outerArc Fq).continuous.comp (affI_continuous 1 twoThirds)⟩
  have hfi : Function.Injective f := (outerArc_injective hFp.inj).comp
    (affI_injective twoThirds_lt_one)
  have hgi : Function.Injective g := W.right_embedding.comp (affI_injective_of_ne hpr)
  have hhi : Function.Injective h := (outerArc_injective hFq.inj).comp
    (affI_injective_of_ne twoThirds_ne_one)
  have hf0 : f 0 = realSegArc Fp 0 := by
    change outerArc Fp (affI twoThirds 1 0) = _
    rw [affI_zero, outerArc_twoThirds]
  have hf1 : f 1 = outerArc Fp 1 := by
    change outerArc Fp (affI twoThirds 1 1) = _; rw [affI_one]
  have hg0 : g 0 = outerArc Fp 1 := by
    change W.right (affI rp rq 0) = _; rw [affI_zero, hrp]
  have hg1 : g 1 = outerArc Fq 1 := by
    change W.right (affI rp rq 1) = _; rw [affI_one, hrq]
  have hh0 : h 0 = outerArc Fq 1 := by
    change outerArc Fq (affI 1 twoThirds 0) = _; rw [affI_zero]
  have hh1 : h 1 = realSegArc Fq 0 := by
    change outerArc Fq (affI 1 twoThirds 1) = _
    rw [affI_one, outerArc_twoThirds]
  have hfτ : ∀ u : unitInterval, twoThirds ≤ affI twoThirds 1 u :=
    fun u ↦ (affI_mem_Icc twoThirds_lt_one.le u).1
  have hhτ : ∀ u : unitInterval, twoThirds ≤ affI 1 twoThirds u := by
    intro u; rw [affI_symm]; exact (affI_mem_Icc twoThirds_lt_one.le _).1
  have hfg : Set.range f ∩ Set.range g = {f 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨s, rfl⟩, ⟨u, hu⟩⟩
      have hR : f s ∈ Set.range W.right := ⟨affI rp rq u, hu⟩
      have hx := outer_tail_meets_right hFp (hfτ s) hR
      exact hx.trans hf1.symm
    · rintro x (rfl : x = f 1)
      exact ⟨⟨1, rfl⟩, ⟨0, hg0.trans hf1.symm⟩⟩
  have hgh : Set.range g ∩ Set.range h = {g 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨u, rfl⟩, ⟨s, hs⟩⟩
      have hR : h s ∈ Set.range W.right := ⟨affI rp rq u, hs.symm⟩
      have hx := outer_tail_meets_right hFq (hhτ s) hR
      exact hs.symm.trans (hx.trans hg1.symm)
    · rintro x (rfl : x = g 1)
      exact ⟨⟨1, rfl⟩, ⟨0, hh0.trans hg1.symm⟩⟩
  have hfh : Set.range f ∩ Set.range h = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨s, hs⟩, ⟨u, hu⟩⟩
    exact Set.disjoint_left.mp hdisj ⟨outerPt _, hs⟩ ⟨outerPt _, hu⟩
  obtain ⟨k, hki, hk0, hk1, hkr⟩ := concat_arc hfi hgi (hf1.trans hg0.symm) hfg
  have hkh : Set.range k ∩ Set.range h = {k 1} := by
    rw [hkr, Set.union_inter_distrib_right, hfh, Set.empty_union, hgh, hk1]
  obtain ⟨θ, hθi, hθ0, hθ1, hθr⟩ := concat_arc hki hhi
    (hk1.trans (hg1.trans hh0.symm)) hkh
  have hθrange : Set.range θ = (Set.range f ∪ Set.range g) ∪ Set.range h := by
    rw [hθr, hkr]
  have hKEp : closure (Fp '' pacRegion) ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inl (Or.inr hx)
  have hKEq : closure (Fq '' pacRegion) ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inr hx
  have hRE : Set.range W.right ⊆ E := by
    rw [hE]; exact fun _ hx ↦ Or.inl (Or.inl (right_subset_carrier W hx))
  have hFqfr : ∀ τ, outerArc Fq τ ∈ frontier E := by
    intro τ
    have hE' : E = W.carrier ∪ closure (Fq '' pacRegion) ∪ closure (Fp '' pacRegion) := by
      rw [hE]; ext x; simp only [Set.mem_union]; tauto
    have hEint' := corner_data_interior hJ W hFq hFp hdisj.symm hE'
    exact outerArc_mem_frontier hFq hdisj.symm hE' hEint' τ
  refine ⟨θ, hθi, ?_, hθ0.trans (hk0.trans hf0), hθ1.trans hh1, ?_, ?_⟩
  · rw [hθrange]
    rintro x ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
    · exact outerArc_mem_frontier hFp hdisj hE hEint _
    · exact right_middle_mem_frontier hFp hFq hE hEint hrp hrq hqp hpq u
    · exact hFqfr _
  · rw [hθrange]
    rintro x ((⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩)
    · exact hpT (outerArc_mem_range Fp _)
    · exact hRT ⟨_, rfl⟩
    · exact hqT (outerArc_mem_range Fq _)
  · apply Set.disjoint_left.mpr
    intro x hx hxcl
    apply not_mem_closure_of_safe (E := E) (b := b) (x := x) ?_ hxcl
    rw [hθrange] at hx
    rcases hx with (⟨u, rfl⟩ | ⟨u, rfl⟩) | ⟨u, rfl⟩
    · exact outer_piece_safe hJ hFp hKEp hRE (hfτ u)
    · have hmid := affI_interior (right_outer_param_interior hFp hrp)
        (right_outer_param_interior hFq hrq) u
      obtain ⟨N, hN, hxN, hNb⟩ := local_arc_nbhd b W.right_embedding W.right_on hmid.1 hmid.2
      exact ⟨N, hN, hxN, fun y hy ↦ hRE (hNb ⟨hy.2, hy.1⟩)⟩
    · exact outer_piece_safe hJ hFq hKEq hRE (hhτ u)

end Topo.PLBigonSurgery
