import Topo.ArcSurgerySideSplit

/-! Actual matching of adjacent bands from their shared normal and isolated boundary. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.InitialMatch
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem base_before_not_right (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    {u : unitInterval} (hu : u < 1) : B₁.map (u, 0) ∉ Set.range B₂.map := by
  intro hQ
  have hpar : affI s c u < c := lt_of_le_of_ne (affI_mem_Icc hsc.le u).2 (by
    intro he
    exact hu.ne (affI_injective hsc (he.trans (affI_one s c).symm)))
  rw [B₁.base] at hQ
  have hsrc : D.raw.param (affI s c u) ∈ D.raw.param '' Set.Icc c t := by
    rw [← B₂.raw_exact]
    exact ⟨Set.mem_range_self (affI s c u), hQ⟩
  obtain ⟨v, hv, he⟩ := hsrc
  have heq : v = affI s c u := (D.raw.segment hne).injective he
  exact hpar.not_ge (hv.1.trans_eq heq)

/-- Isolating the second boundary and its shared normal is enough to rule out
two-dimensional overlap near the join. No simultaneous straight chart is required. -/
theorem local_intersection
    (hne : D.raw.first ≠ D.raw.last) {s c t : unitInterval} (hsc : s < c)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    {U : Set Space} (hU : IsOpen U) (hcU : D.raw.param c ∈ U)
    {γ : C(unitInterval, Space)}
    (hγ : Set.range γ ⊆ Set.range (RectSeam.fiber B₁.map 1))
    (hfront : ∀ y ∈ U, y ∈ frontier (Set.range B₂.map) ↔
      y ∈ B₂.map '' RectSeam.bottom ∪ Set.range γ) :
    ∃ N : Set Space, IsOpen N ∧ D.raw.param c ∈ N ∧
      (Set.range B₁.map ∩ Set.range B₂.map) ∩ N ⊆
        Set.range (RectSeam.fiber B₁.map 1) := by
  let Q := Set.range B₂.map
  have hQc : IsClosed Q := (isCompact_range B₂.map.continuous).isClosed
  have hfoot : B₁.map (1, 0) = D.raw.param c := by rw [B₁.base, affI_one]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage B₁.map.continuous) (1, 0) (by
      change B₁.map (1, 0) ∈ U
      rw [hfoot]; exact hcU)
  let ε : unitInterval := ⟨min (r / 2) (1 / 4), by
    constructor
    · exact le_min (by linarith) (by norm_num)
    · exact (min_le_right _ _).trans (by norm_num)⟩
  have hε : 0 < ε := by
    change (0 : ℝ) < min (r / 2) (1 / 4)
    exact lt_min (by linarith) (by norm_num)
  have hεr : (ε : ℝ) < r := by
    exact (min_le_left (r / 2) (1 / 4)).trans_lt (by linarith)
  let v := unitInterval.symm ε
  have hv : v < 1 := by
    change (1 - (ε : ℝ)) < 1
    have hε' : (0 : ℝ) < ε := hε
    linarith
  have hsmall : ∀ p : Rectangle, v ≤ p.1 → p.2 ≤ ε → B₁.map p ∈ U := by
    intro p hp₁ hp₂
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Subtype.dist_eq, Subtype.dist_eq,
      Real.dist_eq, Real.dist_eq]
    have hp₁' : 1 - (ε : ℝ) ≤ (p.1 : ℝ) := hp₁
    have hp₂' : (p.2 : ℝ) ≤ ε := hp₂
    change |(p.1 : ℝ) - 1| < r ∧ |(p.2 : ℝ) - 0| < r
    constructor
    · rw [abs_of_nonpos (by linarith [p.1.2.2])]
      linarith
    · rw [sub_zero, abs_of_nonneg p.2.2.1]
      exact hp₂'.trans_lt hεr
  let C : Set Rectangle := Set.Ioo v 1 ×ˢ Set.Ioo 0 ε
  let S : Set Space := B₁.map '' C
  have hpre : IsPreconnected S :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image B₁.map B₁.map.continuous.continuousOn
  have hnotfront : ∀ y ∈ S, y ∉ frontier Q := by
    rintro y ⟨p, hp, rfl⟩ hf
    have hpU : B₁.map p ∈ U := hsmall p hp.1.1.le hp.2.2.le
    rcases (hfront _ hpU).mp hf with ⟨q, hq, he⟩ | hγy
    · have hraw : B₁.map p ∈ D.raw.carrier := by
        have hq0 : q.2 = 0 := hq.2
        rw [← he, show q = (q.1, 0) from Prod.ext rfl hq0, B₂.base]
        exact Set.mem_range_self _
      exact (PositiveBands.normal_free D B₁ p.1 hp.2.1.ne').1 hraw
    · obtain ⟨d, hd⟩ := hγ hγy
      have he : (1, d) = p := B₁.injective hd
      exact hp.1.2.ne (congrArg Prod.fst he).symm
  have hcover : S ⊆ interior Q ∪ Qᶜ := by
    intro y hy
    by_cases hyQ : y ∈ Q
    · left
      by_contra hn
      exact hnotfront y hy (hQc.frontier_eq ▸ ⟨hyQ, hn⟩)
    · exact Or.inr hyQ
  let u := affI v 1 mid
  have hu := affI_lt hv (show (0 : unitInterval) < mid by
    change (0 : ℝ) < 1 / 2; norm_num) (show mid < (1 : unitInterval) by
    change (1 / 2 : ℝ) < 1; norm_num)
  have hxcl : B₁.map (u, 0) ∈ closure S := by
    apply image_closure_subset_closure_image B₁.map.continuous
    refine ⟨(u, 0), ?_, rfl⟩
    change (u, (0 : unitInterval)) ∈ closure (Set.Ioo v 1 ×ˢ Set.Ioo 0 ε)
    rw [closure_prod_eq, closure_Ioo hv.ne, closure_Ioo hε.ne]
    exact ⟨⟨hu.1.le, hu.2.le⟩, ⟨le_rfl, hε.le⟩⟩
  have hout : S ⊆ Qᶜ := by
    have hdis : Disjoint (interior Q) Qᶜ :=
      Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
    rcases hpre.subset_or_subset isOpen_interior hQc.isOpen_compl hdis hcover with hi | ho
    · have hclQ : closure S ⊆ Q := closure_minimal (fun y hy ↦ interior_subset (hi hy)) hQc
      exact False.elim (base_before_not_right D hne hsc B₁ B₂ hu.2 (hclQ hxcl))
    · exact ho
  let F : Set Rectangle := {p | p.1 ≤ v ∨ ε ≤ p.2}
  have hF : IsClosed F :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  let N : Set Space := (B₁.map '' F)ᶜ
  have hN : IsOpen N := (hF.isCompact.image B₁.map.continuous).isClosed.isOpen_compl
  have hxN : D.raw.param c ∈ N := by
    rintro ⟨p, hp, he⟩
    have hep : p = (1, 0) := B₁.injective (he.trans hfoot.symm)
    rcases hep ▸ hp with hh | hh
    · exact hv.not_ge hh
    · exact hε.not_ge hh
  refine ⟨N, hN, hxN, ?_⟩
  rintro y ⟨⟨⟨p, hp⟩, hyQ⟩, hyN⟩
  have hpF : p ∉ F := fun h ↦ hyN ⟨p, h, hp⟩
  have hp₁ : v < p.1 := not_le.mp (fun h ↦ hpF (Or.inl h))
  have hp₂ : p.2 < ε := not_le.mp (fun h ↦ hpF (Or.inr h))
  by_cases hp1 : p.1 = 1
  · exact ⟨p.2, (congrArg B₁.map (show (1, p.2) = p from
      Prod.ext hp1.symm rfl)).trans hp⟩
  have hp1lt : p.1 < 1 := lt_of_le_of_ne p.1.2.2 hp1
  by_cases hp0 : p.2 = 0
  · have hpy : B₁.map p ∈ Q := hp.symm ▸ hyQ
    have hpeta : p = (p.1, 0) := Prod.ext rfl hp0
    rw [hpeta] at hpy
    exact False.elim (base_before_not_right D hne hsc B₁ B₂ hp1lt hpy)
  have hp0lt : 0 < p.2 := lt_of_le_of_ne p.2.2.1 (Ne.symm hp0)
  exact False.elim (hout ⟨p, ⟨⟨hp₁, hp1lt⟩, ⟨hp0lt, hp₂⟩⟩, hp⟩ hyQ)

/-- Actual shared normals now supply every field of the existing matching certificate. -/
theorem matching (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (k : C(unitInterval, Space)) (hk : Function.Injective k)
    (hk0 : k 0 = RectSeam.fiber B₁.map 1 0)
    (hkg : Set.range k ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
      Set.range (RectSeam.fiber B₂.map 0)) : Nonempty (Assembly.Matching D B₁ B₂) := by
  obtain ⟨γ, _, _, hγ, U, hU, hcU, _, hfront⟩ :=
    SharedBoundary.isolate D hJ B₁ B₂ k hk hk0 hkg
  obtain ⟨N, hN, hcN, hlocal⟩ := local_intersection D hne hsc B₁ B₂ hU hcU
    (fun y hy ↦ (hγ hy).1) hfront
  exact ⟨⟨k, hk, hk0, hkg, N, hN, hcN, hlocal⟩⟩

theorem ordinary_step (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s c : unitInterval} (hsc : s < c)
    (B : PositiveBands.Data D s c) (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : D.raw.param c ≠ w.param D.time) :
    ∃ t : unitInterval, c < t ∧ Nonempty (PositiveBands.Data D s t) := by
  obtain ⟨t, hct, Q, B', _, _, _, k, hk, hk0, hkg, _⟩ :=
    ActualStep.ordinary_matched_normals D ht hJ hS hA hne B hc0 hc1 hcut
  have hstart : k 0 = RectSeam.fiber B'.map 1 0 := by
    change k 0 = B'.map (1, 0)
    rw [B'.base, affI_one]
    exact hk0
  obtain ⟨M⟩ := matching D hJ hne hsc B' Q k hk hstart hkg
  exact ⟨t, hct, Assembly.advance_matched D hJ hne hsc hct B' Q M⟩

end Topo.MarkedSphere.ArcSurgerySideSplit.InitialMatch
