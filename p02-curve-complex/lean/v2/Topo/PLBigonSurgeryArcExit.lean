import Topo.PLBigonSurgerySubArc

/-!
# An arc meets a closed set in a subarc and leaves it only at two points

Purely topological: if `E` is closed, `a ∩ E` is connected, and the two endpoints of the arc `a`
are not in `E`, then `a ∩ E` is a subarc `a '' [the integration, the integration]` with `0 < the integration`, `the integration < 1`, the arc leaves `E`
only at `a the integration` and `a the integration`, and these two points are frontier points of `E`.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem arc_exit {Z : Set Space} (w : SegmentWitness Z) {E : Set Space} (hE : IsClosed E)
    (hconn : IsConnected (Z ∩ E)) (h0 : w.param 0 ∉ E) (h1 : w.param 1 ∉ E)
    (hne : ∃ x ∈ Z ∩ E, ∃ y ∈ Z ∩ E, x ≠ y) :
    ∃ t0 t1 : unitInterval, 0 < t0 ∧ t0 < t1 ∧ t1 < 1 ∧ Z ∩ E = w.param '' Set.Icc t0 t1 ∧
      closure (Z \ E) ∩ E ⊆ {w.param t0, w.param t1} ∧
      w.param t0 ∈ frontier E ∧ w.param t1 ∈ frontier E := by
  have hZ : IsClosed Z := by
    rw [← w.image]
    exact (w.continuous.isClosedEmbedding w.injective).isClosed_range
  obtain ⟨t0, t1, hle, hC⟩ := subarc_of_closed_connected w (hZ.inter hE) hconn Set.inter_subset_left
  have hpar : ∀ s, w.param s ∈ Z := fun s ↦ w.image.subset (Set.mem_range_self s)
  have hmemC : ∀ s, w.param s ∈ E → s ∈ Set.Icc t0 t1 := by
    intro s hs
    have : w.param s ∈ Z ∩ E := ⟨hpar s, hs⟩
    rw [hC] at this
    obtain ⟨s', hs', hss'⟩ := this
    have : s' = s := w.injective hss'
    rw [← this]
    exact hs'
  have hC' : ∀ s, s ∈ Set.Icc t0 t1 → w.param s ∈ E := by
    intro s hs
    have : w.param s ∈ w.param '' Set.Icc t0 t1 := ⟨s, hs, rfl⟩
    rw [← hC] at this
    exact this.2
  have ht0 : 0 < t0 := by
    rcases eq_or_lt_of_le t0.2.1 with h | h
    · exfalso
      apply h0
      have : t0 = 0 := Subtype.ext h.symm
      rw [← this]
      exact hC' t0 ⟨le_rfl, hle⟩
    · exact h
  have ht1 : t1 < 1 := by
    rcases eq_or_lt_of_le t1.2.2 with h | h
    · exfalso
      apply h1
      have : t1 = 1 := Subtype.ext h
      rw [← this]
      exact hC' t1 ⟨hle, le_rfl⟩
    · exact h
  have hlt : t0 < t1 := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    obtain ⟨x, hx, y, hy, hxy⟩ := hne
    rw [hC] at hx hy
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨s', hs', rfl⟩ := hy
    have h1 : s = t0 := le_antisymm (heq ▸ hs.2) hs.1
    have h2 : s' = t0 := le_antisymm (heq ▸ hs'.2) hs'.1
    exact hxy (by rw [h1, h2])
  refine ⟨t0, t1, ht0, hlt, ht1, hC, ?_, ?_, ?_⟩
  · -- closure (Z ∖ E) ∩ E ⊆ {a the integration, a the integration}
    have hY : IsClosed (w.param '' Set.Icc 0 t0 ∪ w.param '' Set.Icc t1 1) := by
      refine IsClosed.union ?_ ?_
      · exact (isCompact_Icc.image w.continuous).isClosed
      · exact (isCompact_Icc.image w.continuous).isClosed
    have hsub : Z \ E ⊆ w.param '' Set.Icc 0 t0 ∪ w.param '' Set.Icc t1 1 := by
      rintro x ⟨hxZ, hxE⟩
      rw [← w.image] at hxZ
      obtain ⟨s, rfl⟩ := hxZ
      have hs : s ∉ Set.Icc t0 t1 := fun h ↦ hxE (hC' s h)
      rcases lt_or_ge s t0 with hlt0 | hge
      · exact Or.inl ⟨s, ⟨s.2.1, hlt0.le⟩, rfl⟩
      · have : t1 < s := by
          by_contra hnot
          exact hs ⟨hge, not_lt.mp hnot⟩
        exact Or.inr ⟨s, ⟨this.le, s.2.2⟩, rfl⟩
    rintro x ⟨hxcl, hxE⟩
    have hxY := closure_minimal hsub hY hxcl
    have hxZ : x ∈ Z ∩ E := by
      rcases hxY with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> exact ⟨hpar s, hxE⟩
    rw [hC] at hxZ
    obtain ⟨s', hs', rfl⟩ := hxZ
    rcases hxY with ⟨s, hs, hss⟩ | ⟨s, hs, hss⟩
    · have : s = s' := w.injective hss
      subst this
      left
      have : s = t0 := le_antisymm hs.2 hs'.1
      rw [this]
    · have : s = s' := w.injective hss
      subst this
      right
      have : s = t1 := le_antisymm hs'.2 hs.1
      rw [this]
      exact Set.mem_singleton _
  · -- a the integration ∈ frontier E
    have hmem : w.param t0 ∈ E := hC' t0 ⟨le_rfl, hle⟩
    rw [hE.frontier_eq]
    refine ⟨hmem, fun hint ↦ ?_⟩
    have hnhds : E ∈ 𝓝 (w.param t0) := mem_interior_iff_mem_nhds.mp hint
    have hcont : ContinuousAt w.param t0 := w.continuous.continuousAt
    have hpre : w.param ⁻¹' E ∈ 𝓝 t0 := hcont hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    -- a point slightly to the left of the integration
    let τ : unitInterval := ⟨max 0 ((t0 : ℝ) - ε / 2), by
      constructor
      · exact le_max_left _ _
      · exact max_le zero_le_one (by linarith [t0.2.2, hε])⟩
    have hτd : dist τ t0 < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |max 0 ((t0 : ℝ) - ε / 2) - t0| < ε
      rw [abs_lt]
      have h0' : (0 : ℝ) < t0 := ht0
      constructor
      · rcases le_total 0 ((t0 : ℝ) - ε / 2) with h | h
        · rw [max_eq_right h]
          linarith
        · rw [max_eq_left h]
          linarith
      · have := max_le (t0.2.1 : (0 : ℝ) ≤ t0) (by linarith : (t0 : ℝ) - ε / 2 ≤ t0)
        linarith
    have hτE : w.param τ ∈ E := hball hτd
    have hτI := hmemC τ hτE
    have : t0 ≤ τ := hτI.1
    have h0' : (0 : ℝ) < t0 := ht0
    change (t0 : ℝ) ≤ max 0 ((t0 : ℝ) - ε / 2) at this
    rcases le_total 0 ((t0 : ℝ) - ε / 2) with h | h
    · rw [max_eq_right h] at this
      linarith
    · rw [max_eq_left h] at this
      linarith
  · -- a the integration ∈ frontier E
    have hmem : w.param t1 ∈ E := hC' t1 ⟨hle, le_rfl⟩
    rw [hE.frontier_eq]
    refine ⟨hmem, fun hint ↦ ?_⟩
    have hnhds : E ∈ 𝓝 (w.param t1) := mem_interior_iff_mem_nhds.mp hint
    have hcont : ContinuousAt w.param t1 := w.continuous.continuousAt
    have hpre : w.param ⁻¹' E ∈ 𝓝 t1 := hcont hnhds
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
    let τ : unitInterval := ⟨min 1 ((t1 : ℝ) + ε / 2), by
      constructor
      · exact le_min zero_le_one (by linarith [t1.2.1, hε])
      · exact min_le_left _ _⟩
    have hτd : dist τ t1 < ε := by
      rw [Subtype.dist_eq, Real.dist_eq]
      change |min 1 ((t1 : ℝ) + ε / 2) - t1| < ε
      rw [abs_lt]
      have h1' : (t1 : ℝ) < 1 := ht1
      constructor
      · have := min_le_right 1 ((t1 : ℝ) + ε / 2)
        have h2 : (t1 : ℝ) ≤ min 1 ((t1 : ℝ) + ε / 2) := le_min t1.2.2 (by linarith)
        linarith
      · rcases le_total 1 ((t1 : ℝ) + ε / 2) with h | h
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right h]
          linarith
    have hτE : w.param τ ∈ E := hball hτd
    have hτI := hmemC τ hτE
    have : τ ≤ t1 := hτI.2
    have h1' : (t1 : ℝ) < 1 := ht1
    change min 1 ((t1 : ℝ) + ε / 2) ≤ (t1 : ℝ) at this
    rcases le_total 1 ((t1 : ℝ) + ε / 2) with h | h
    · rw [min_eq_left h] at this
      linarith
    · rw [min_eq_right h] at this
      linarith

end Topo.PLBigonSurgery
