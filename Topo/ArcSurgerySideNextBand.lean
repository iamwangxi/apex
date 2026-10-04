import Topo.ArcSurgerySideEntryBand

/-! Actual ordinary extensions in the half-side selected by the current
normal. The new normal enters the same parent disk. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.NextBand
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem of_disk (hne : D.raw.first ≠ D.raw.last) {s t : unitInterval} (hst : s < t)
    {E : Set Space} (P : DiskPatch E)
    (hsource : D.raw.param '' Set.Icc s t ⊆ frontier E)
    (hR : Disjoint D.raw.carrier (interior E))
    (hA : Disjoint a.toArc.interior (interior E)) :
    ∃ B : PositiveBands.Data D s t,
      Set.range B.map ⊆ E ∧ B.map '' RectSeam.offBottom ⊆ interior E := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI s t u), D.raw.param.continuous.comp (affI_continuous s t)⟩
  have hψi : Function.Injective ψ := (D.raw.segment hne).injective.comp (affI_injective hst)
  have hψimage : Set.range ψ = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI s t u, affI_mem_Icc hst.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hst hu
      exact ⟨v, by change D.raw.param (affI s t v) = D.raw.param u; rw [hv]⟩
  have hψR : Set.range ψ ⊆ D.raw.carrier := by
    rintro y ⟨u, rfl⟩
    exact Set.mem_range_self (affI s t u)
  have hRaw : (D.raw.carrier ∩ E) ∩ Set.univ ⊆ frontier E := by
    rintro y ⟨⟨hyR, hyE⟩, _⟩
    rw [P.closed.frontier_eq]
    exact ⟨hyE, fun hi ↦ Set.disjoint_left.mp hR hyR hi⟩
  obtain ⟨f, hfi, hbase, hFE, hraw, hfree, hexact, hinside⟩ :=
    EntryBand.exists_free_band P hψi (hψimage ▸ hsource) hψR
      isOpen_univ (Set.subset_univ _) hRaw (hA.mono_right Set.inter_subset_left)
  rw [hψimage] at hexact
  exact ⟨⟨f, hfi, hbase, hexact, hraw, hfree⟩,
    fun y hy ↦ (hFE hy).1, hinside⟩

theorem source_frontier (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (b : Bool)
    (hFR : ∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) :
    D.raw.carrier ∩ (F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) ⊆
      frontier (HalfWindow.chartHalfDisk F b) := by
  rintro y ⟨hyR, z, hz, rfl⟩
  have him := (hFR z).mp hyR
  rw [HalfWindow.chartHalfDisk_frontier hJ hFi]
  refine ⟨z, ⟨hz.le, ?_, Or.inr ?_⟩, rfl⟩
  · cases b <;> simp [HalfWindow.height, him]
  · cases b <;> simp [HalfWindow.height, him]

theorem round_boundary (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (b : Bool)
    (hFR : ∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) :
    ∀ y ∈ F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2},
      y ∈ frontier (HalfWindow.chartHalfDisk F b) ↔ y ∈ D.raw.carrier := by
  rintro y ⟨z, hz, rfl⟩
  constructor
  · intro hf
    rw [HalfWindow.chartHalfDisk_frontier hJ hFi] at hf
    obtain ⟨u, hu, he⟩ := hf
    have heq : u = z := hFi he
    subst u
    apply (hFR z).mpr
    have hh : HalfWindow.height b z.1 = 0 := hu.2.2.resolve_left hz.ne
    cases b <;> simpa [HalfWindow.height] using hh
  · intro hr
    exact source_frontier D hJ hFi b hFR ⟨hr, z, hz, rfl⟩

/-- At an ordinary endpoint, a genuine next band is chosen on the actual
half-side of the current right normal. No side-choice provider is needed. -/
theorem ordinary (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) {s c : unitInterval}
    (B : PositiveBands.Data D s c) (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : D.raw.param c ≠ w.param D.time) :
    ∃ t : unitInterval, c < t ∧ ∃ Q : PositiveBands.Data D c t,
      ∃ E : Set Space, ∃ _P : DiskPatch E,
        Disjoint E marks ∧ Disjoint D.raw.carrier (interior E) ∧
        Disjoint a.toArc.interior (interior E) ∧
        RectSeam.fiber B.map 1 0 ∈ frontier E ∧
        RectSeam.fiber B.map 1 1 ∉ E ∧
        (∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε →
          RectSeam.fiber B.map 1 u ∈ interior E) ∧
        Set.range Q.map ⊆ E ∧ Q.map '' RectSeam.offBottom ⊆ interior E ∧
        (∃ U : Set Space, IsOpen U ∧ D.raw.param c ∈ U ∧
          ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier) := by
  obtain ⟨F, b, hFi, hF0, hFR, _, P, hm, hR, hA, hfoot, hout, hentry⟩ :=
    OrdinaryWindow.right_normal_window D ht hJ B hc0 hc1 hcut
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI c 1 u), D.raw.param.continuous.comp (affI_continuous c 1)⟩
  have hψ0 : ψ 0 ∈ U := by
    refine ⟨⟨0, by simp⟩, by simp, ?_⟩
    change F ⟨0, by simp⟩ = D.raw.param (affI c 1 0)
    rw [affI_zero, hF0]
  obtain ⟨ε, hε, hprefix⟩ := NormalEntry.initial_open_segment ψ
    (HalfWindow.small_round_image_open hJ hFi) hψ0
  let t := affI c 1 ε
  have hct : c < t := by
    have hε' : (0 : ℝ) < ε := hε
    have hc' : (c : ℝ) < 1 := hc1
    change (c : ℝ) < (1 - (ε : ℝ)) * (c : ℝ) + (ε : ℝ) * 1
    nlinarith [mul_pos hε' (sub_pos.mpr hc')]
  have hsource : D.raw.param '' Set.Icc c t ⊆ frontier (HalfWindow.chartHalfDisk F b) := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := affI_surj hct hu
    have hcomp : affI c t v = affI c 1 (affI 0 ε v) := by
      apply Subtype.ext
      change (1 - (v : ℝ)) * (c : ℝ) + (v : ℝ) *
        ((1 - (ε : ℝ)) * (c : ℝ) + (ε : ℝ) * 1) =
        (1 - ((1 - (v : ℝ)) * 0 + (v : ℝ) * (ε : ℝ))) * (c : ℝ) +
        ((1 - (v : ℝ)) * 0 + (v : ℝ) * (ε : ℝ)) * 1
      ring
    apply source_frontier D hJ hFi b hFR
    refine ⟨Set.mem_range_self u, ?_⟩
    have hh := hprefix (affI 0 ε v) (affI_mem_Icc hε.le v).2
    change D.raw.param (affI c 1 (affI 0 ε v)) ∈ U at hh
    rw [← hcomp, hv] at hh
    exact hh
  obtain ⟨Q, hQE, hQI⟩ := of_disk D hne hct P hsource hR hA
  refine ⟨t, hct, Q, HalfWindow.chartHalfDisk F b, P,
    hm, hR, hA, hfoot, hout, hentry, hQE, hQI, U,
    HalfWindow.small_round_image_open hJ hFi, ?_, round_boundary D hJ hFi b hFR⟩
  exact ⟨⟨0, by simp⟩, by simp, hF0⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.NextBand
