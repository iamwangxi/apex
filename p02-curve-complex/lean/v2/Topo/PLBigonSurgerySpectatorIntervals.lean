import Topo.PLBigonSurgeryInteriorSurgery

/-! Embedded intervals with arbitrary endpoints, for a local window on a based loop. -/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

structure IntervalWitness (Z : Set Space) where
  param : unitInterval → Space
  continuous : Continuous param
  injective : Function.Injective param
  image : Set.range param = Z

theorem subarc_of_closed_connected {Z : Set Space} (w : IntervalWitness Z) {C : Set Space}
    (hC : IsClosed C) (hconn : IsConnected C) (hCZ : C ⊆ Z) :
    ∃ t0 t1 : unitInterval, t0 ≤ t1 ∧ C = w.param '' Set.Icc t0 t1 := by
  let f : C(unitInterval, Space) := ⟨w.param, w.continuous⟩
  have hemb : Topology.IsClosedEmbedding f := w.continuous.isClosedEmbedding w.injective
  let S : Set unitInterval := f ⁻¹' C
  have hSc : IsClosed S := hC.preimage f.continuous
  have hSimg : f '' S = C := by
    rw [Set.image_preimage_eq_inter_range]
    apply Set.inter_eq_left.mpr
    intro x hx
    rw [← w.image] at hCZ
    exact hCZ hx
  have hSpre : IsPreconnected S := by
    apply hemb.isInducing.isPreconnected_image.mp
    rw [hSimg]
    exact hconn.isPreconnected
  obtain ⟨x, hx⟩ := hconn.nonempty
  have hxS : ∃ t, t ∈ S := by
    have : x ∈ f '' S := by rw [hSimg]; exact hx
    obtain ⟨t, ht, _⟩ := this
    exact ⟨t, ht⟩
  have hSne : S.Nonempty := hxS
  have hScomp : IsCompact S := hSc.isCompact
  have hord : S.OrdConnected := isPreconnected_iff_ordConnected.mp hSpre
  have hmin : sInf S ∈ S := hScomp.sInf_mem hSne
  have hmax : sSup S ∈ S := hScomp.sSup_mem hSne
  have hS : S = Set.Icc (sInf S) (sSup S) := by
    apply Set.Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hScomp.bddBelow ht, le_csSup hScomp.bddAbove ht⟩
    · exact hord.out hmin hmax
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = sInf S := ⟨_, rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1, t1 = sSup S := ⟨_, rfl⟩
  rw [← ht0, ← ht1] at hS
  have hle : t0 ≤ t1 := by
    rw [ht0, ht1]
    exact le_trans (csInf_le hScomp.bddBelow hmax) le_rfl
  refine ⟨t0, t1, hle, ?_⟩
  calc C = f '' S := hSimg.symm
    _ = f '' Set.Icc t0 t1 := by rw [hS]
    _ = w.param '' Set.Icc t0 t1 := rfl

theorem arc_exit {Z : Set Space} (w : IntervalWitness Z) {E : Set Space} (hE : IsClosed E)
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

theorem mem_Icc_of_image {Z : Set Space} (w : IntervalWitness Z) {t0 t1 s : unitInterval}
    (h : w.param s ∈ w.param '' Set.Icc t0 t1) : s ∈ Set.Icc t0 t1 := by
  obtain ⟨u, hu, hus⟩ := h
  rw [w.injective hus] at hu
  exact hu

theorem exit_isolated_abstract {Z E A : Set Space} (w : IntervalWitness A) {t0 t1 : unitInterval}
    (hZE : Z ∩ E = w.param '' Set.Icc t0 t1) (ht01 : t0 ≤ t1)
    (hfr0 : w.param t0 ∈ frontier E) (hfr1 : w.param t1 ∈ frontier E)
    {ι : Type*} (x y : ι → unitInterval)
    (hcov : ∀ t ∈ Set.Icc t0 t1, ∃ i, t ∈ Set.Icc (x i) (y i))
    (hsub : ∀ i, w.param '' Set.Icc (x i) (y i) ⊆ Z ∩ E)
    (hgood : ∀ i, (x i < y i ∧ w.param '' Set.Ioo (x i) (y i) ⊆ interior E) ∨
      (w.param (x i) ∈ interior E ∧ w.param (y i) ∈ interior E)) :
    (∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E) ∧
    (∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E) := by
  have hends : ∀ i, x i ≤ y i → t0 ≤ x i ∧ y i ≤ t1 := by
    intro i hxy
    have h1 : x i ∈ Set.Icc t0 t1 := by
      apply mem_Icc_of_image w
      rw [← hZE]
      exact hsub i ⟨x i, ⟨le_rfl, hxy⟩, rfl⟩
    have h2 : y i ∈ Set.Icc t0 t1 := by
      apply mem_Icc_of_image w
      rw [← hZE]
      exact hsub i ⟨y i, ⟨hxy, le_rfl⟩, rfl⟩
    exact ⟨h1.1, h2.2⟩
  constructor
  · obtain ⟨i, hi⟩ := hcov t0 ⟨le_rfl, ht01⟩
    have hxy : x i ≤ y i := hi.1.trans hi.2
    have hxe : x i = t0 := le_antisymm hi.1 (hends i hxy).1
    rcases hgood i with ⟨hlt, hint⟩ | ⟨hxin, -⟩
    · refine ⟨y i, by rw [← hxe]; exact hlt, fun t ht0 hty ↦ hint ⟨t, ⟨?_, hty⟩, rfl⟩⟩
      rw [hxe]
      exact ht0
    · exfalso
      rw [hxe] at hxin
      exact hfr0.2 hxin
  · obtain ⟨j, hj⟩ := hcov t1 ⟨ht01, le_rfl⟩
    have hxy : x j ≤ y j := hj.1.trans hj.2
    have hye : y j = t1 := le_antisymm (hends j hxy).2 hj.2
    rcases hgood j with ⟨hlt, hint⟩ | ⟨-, hyin⟩
    · refine ⟨x j, by rw [← hye]; exact hlt, fun t htx ht1 ↦ hint ⟨t, ⟨htx, ?_⟩, rfl⟩⟩
      rw [hye]
      exact ht1
    · exfalso
      rw [hye] at hyin
      exact hfr1.2 hyin

theorem exit_isolated_three {Z E A : Set Space} (w : IntervalWitness A) {t0 t1 : unitInterval}
    (hZE : Z ∩ E = w.param '' Set.Icc t0 t1) (ht01 : t0 ≤ t1)
    (hfr0 : w.param t0 ∈ frontier E) (hfr1 : w.param t1 ∈ frontier E)
    (x1 y1 x2 y2 x3 y3 : unitInterval)
    (hcov : ∀ t ∈ Set.Icc t0 t1, t ∈ Set.Icc x1 y1 ∨ t ∈ Set.Icc x2 y2 ∨ t ∈ Set.Icc x3 y3)
    (hsub1 : w.param '' Set.Icc x1 y1 ⊆ Z ∩ E) (hsub2 : w.param '' Set.Icc x2 y2 ⊆ Z ∩ E)
    (hsub3 : w.param '' Set.Icc x3 y3 ⊆ Z ∩ E)
    (hg1 : (x1 < y1 ∧ w.param '' Set.Ioo x1 y1 ⊆ interior E) ∨
      (w.param x1 ∈ interior E ∧ w.param y1 ∈ interior E))
    (hg2 : (x2 < y2 ∧ w.param '' Set.Ioo x2 y2 ⊆ interior E) ∨
      (w.param x2 ∈ interior E ∧ w.param y2 ∈ interior E))
    (hg3 : (x3 < y3 ∧ w.param '' Set.Ioo x3 y3 ⊆ interior E) ∨
      (w.param x3 ∈ interior E ∧ w.param y3 ∈ interior E)) :
    (∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E) ∧
    (∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E) := by
  refine exit_isolated_abstract w hZE ht01 hfr0 hfr1 (ι := Fin 3) ![x1, x2, x3] ![y1, y2, y3]
    ?_ ?_ ?_
  · intro t ht
    rcases hcov t ht with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  · intro i
    fin_cases i
    · exact hsub1
    · exact hsub2
    · exact hsub3
  · intro i
    fin_cases i
    · exact hg1
    · exact hg2
    · exact hg3

theorem source_properArc {Z : Set Space} (w : IntervalWitness Z) {D : Set Space} (P : DiskPatch D)
    {t0 t1 : unitInterval} (ht01 : t0 < t1) (hsub : w.param '' Set.Icc t0 t1 ⊆ D)
    (hfr0 : w.param t0 ∈ frontier D) (hfr1 : w.param t1 ∈ frontier D)
    (hint : ∀ t, t0 < t → t < t1 → w.param t ∈ interior D) :
    ∃ src : ProperDiskArc,
      Subtype.val '' (P.chart '' Set.range src.param) = w.param '' Set.Icc t0 t1 ∧
      (P.chart (src.param 0)).1 = w.param t0 ∧ (P.chart (src.param 1)).1 = w.param t1 := by
  let q := DiskArc.Patch.patchCoordinates P
  let σ : unitInterval → D := fun s ↦
    ⟨w.param (affI t0 t1 s), hsub ⟨_, affI_mem_Icc ht01.le s, rfl⟩⟩
  have hσc : Continuous σ :=
    (w.continuous.comp (affI_continuous t0 t1)).subtype_mk _
  let z : unitInterval → GenusTwo.Disk := fun s ↦ q.equiv.symm (σ s)
  have hzc : Continuous z := q.equiv.symm.continuous.comp hσc
  have hqz : ∀ s, q.equiv (z s) = σ s := fun s ↦ q.equiv.apply_symm_apply (σ s)
  let pm : C(unitInterval, ClosedDisc) :=
    ⟨fun s ↦ DiskArc.Patch.complexDiscEquiv (z s),
      DiskArc.Patch.complexDiscEquiv.continuous.comp hzc⟩
  have hchart : ∀ s, (P.chart (pm s)).1 = w.param (affI t0 t1 s) := by
    intro s
    have h := hqz s
    exact congrArg Subtype.val h
  have hinj : Function.Injective pm := by
    intro s s' h
    have h1 : z s = z s' := DiskArc.Patch.complexDiscEquiv.injective h
    have h2 : σ s = σ s' := by rw [← hqz s, ← hqz s', h1]
    have h3 : w.param (affI t0 t1 s) = w.param (affI t0 t1 s') := congrArg Subtype.val h2
    exact affI_injective ht01 (w.injective h3)
  have hbd : ∀ s, pm s ∈ discBoundary ↔ s = 0 ∨ s = 1 := by
    intro s
    have h1 : pm s ∈ discBoundary ↔ w.param (affI t0 t1 s) ∈ frontier D := by
      change ‖(DiskArc.Patch.complexDiscEquiv (z s)).1‖ = 1 ↔ _
      rw [complexDiscEquiv_norm]
      have h2 := q.boundary (z s)
      rw [hqz s] at h2
      exact h2.symm
    rw [h1]
    constructor
    · intro hfr
      by_contra hnot
      push Not at hnot
      have hs0 : 0 < s := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hnot.1)
      have hs1 : s < 1 := lt_of_le_of_ne unitInterval.le_one' hnot.2
      obtain ⟨hl, hr⟩ := affI_lt ht01 hs0 hs1
      exact hfr.2 (hint _ hl hr)
    · rintro (rfl | rfl)
      · rw [affI_zero]; exact hfr0
      · rw [affI_one]; exact hfr1
  refine ⟨⟨pm, hinj, hbd⟩, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact ⟨affI t0 t1 s, affI_mem_Icc ht01.le s, (hchart s).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs⟩ := affI_surj ht01 ht
      exact ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, by rw [hchart s, hs]⟩
  · rw [hchart 0, affI_zero]
  · rw [hchart 1, affI_one]

theorem exists_source_disk_arc (hJ : JordanSchoenflies) {a : Arc} {Z : Set Space} (w : IntervalWitness Z)
    {E : Set Space} (P : DiskPatch E) {t0 t1 : unitInterval}
    (hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1)
    (hcl : closure (a.1 \ E) ∩ E ⊆ {w.param t0, w.param t1})
    (hf0 : w.param t0 ∈ frontier E) (hf1 : w.param t1 ∈ frontier E)
    (ht01 : t0 < t1)
    (hiso0 : ∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E)
    (hiso1 : ∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E)
    {U : Set Space} (hU : IsOpen U) (hEU : E ⊆ U)
    {θ : C(unitInterval, Space)} (hθ : Function.Injective θ) (hθE : Set.range θ ⊆ frontier E)
    (hθ0 : θ 0 = w.param t0) (hθ1 : θ 1 = w.param t1)
    {O G : Set Space} (hO : IsOpen O) (hG : IsOpen G) (hθG : Set.range θ ⊆ G) (hGO : G \ E ⊆ O)
    (hs0O : w.param t0 ∈ O) (hs1O : w.param t1 ∈ O) :
    ∃ D : Set Space, Nonempty (DiskPatch D) ∧ E ⊆ D ∧ D ⊆ U ∧ w.param t0 ∈ frontier D ∧
      w.param t1 ∈ frontier D ∧ a.1 ∩ D = a.1 ∩ E ∧
      (∀ t, t0 < t → t < t1 → w.param t ∈ interior D) ∧
      ∃ β : C(unitInterval, Space), Function.Injective β ∧ Set.range β ⊆ frontier D ∧
        β 0 = w.param t0 ∧ β 1 = w.param t1 ∧ Set.range β ⊆ O := by
  obtain ⟨ε0, hε0, hiso0'⟩ := hiso0
  obtain ⟨ε1, hε1, hiso1'⟩ := hiso1
  have hG0 : IsOpen (w.param '' Set.Icc ε0 1)ᶜ :=
    ((isCompact_Icc.image w.continuous).isClosed).isOpen_compl
  have hG1 : IsOpen (w.param '' Set.Icc 0 ε1)ᶜ :=
    ((isCompact_Icc.image w.continuous).isClosed).isOpen_compl
  have hs0G : w.param t0 ∈ (w.param '' Set.Icc ε0 1)ᶜ := by
    intro h
    have := (mem_Icc_of_image w h).1
    exact absurd hε0 (not_lt.mpr this)
  have hs1G : w.param t1 ∈ (w.param '' Set.Icc 0 ε1)ᶜ := by
    intro h
    have := (mem_Icc_of_image w h).2
    exact absurd hε1 (not_lt.mpr this)
  obtain ⟨N0, N1, hN0, hN1, hs0N, hs1N, hcol⟩ :=
    exists_notched_collar_arc hJ P hf0 hf1 hG0 hG1 hs0G hs1G hθ hθE hθ0 hθ1 hO hG hθG hGO hs0O hs1O
  set Z' : Set Space := closure (a.1 \ E) \ (N0 ∪ N1) with hZ'
  have hZ'c : IsClosed Z' := isClosed_closure.sdiff (hN0.union hN1)
  have hV : IsOpen (U ∩ Z'ᶜ) := hU.inter hZ'c.isOpen_compl
  have hEV : E ⊆ U ∩ Z'ᶜ := by
    intro x hx
    refine ⟨hEU hx, ?_⟩
    rintro ⟨hxcl, hxN⟩
    rcases hcl ⟨hxcl, hx⟩ with rfl | rfl
    · exact hxN (Or.inl hs0N)
    · exact hxN (Or.inr hs1N)
  obtain ⟨D, hDp, hED, hDV, hs0D, hs1D, hDN0, hDN1, hfrD, β, hβi, hβD, hβ0, hβ1, hβO⟩ :=
    hcol _ hV hEV
  obtain ⟨PD⟩ := hDp
  have haD : a.1 ∩ D = a.1 ∩ E := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxa, hxD⟩
      by_contra hxE
      have hxcl : x ∈ closure (a.1 \ E) := subset_closure ⟨hxa, fun h ↦ hxE ⟨hxa, h⟩⟩
      have hxV := hDV hxD
      have hxN : x ∈ N0 ∪ N1 := by
        by_contra hnot
        exact hxV.2 ⟨hxcl, hnot⟩
      rcases hxN with h | h
      · exact hxE ⟨hxa, hDN0 ⟨hxD, h⟩⟩
      · exact hxE ⟨hxa, hDN1 ⟨hxD, h⟩⟩
    · rintro x ⟨hxa, hxE⟩
      exact ⟨hxa, hED hxE⟩
  refine ⟨D, ⟨PD⟩, hED, fun x hx ↦ (hDV hx).1, hs0D, hs1D, haD, ?_, β, hβi, hβD, hβ0, hβ1, hβO⟩
  intro t htl htr
  have hwE : w.param t ∈ E := by
    have : w.param t ∈ a.1 ∩ E := by
      rw [hZE]
      exact ⟨t, ⟨htl.le, htr.le⟩, rfl⟩
    exact this.2
  have hwD : w.param t ∈ D := hED hwE
  rw [mem_interior_iff_notMem_frontier hwD]
  intro hfr
  have hmem := hfrD ⟨hfr, hwE⟩
  rcases hmem with h | h
  · have htε : t < ε0 := by
      by_contra hnot
      exact h ⟨t, ⟨not_lt.mp hnot, unitInterval.le_one'⟩, rfl⟩
    exact hfr.2 (interior_mono hED (hiso0' t htl htε))
  · have htε : ε1 < t := by
      by_contra hnot
      exact h ⟨t, ⟨unitInterval.nonneg', not_lt.mp hnot⟩, rfl⟩
    exact hfr.2 (interior_mono hED (hiso1' t htε htr))

end Topo.PLBigonSurgery.G2
