import Topo.ArcSurgerySideSplit

/-! Whole prescribed boundary bands and two actual normals straightened
in the same raw chart, using the exhibited parent and its entry fields. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideTaskMatching.Prepare
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide ArcSurgerySideSplit

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem whole_band (hne : D.raw.first ≠ D.raw.last) {s c t : unitInterval}
    (hct : c < t) (B : PositiveBands.Data D s c) (P : ExtensionParent D (t := t) B) :
    ∃ Q : PositiveBands.Data D c t,
      Set.range Q.map ⊆ P.disk ∩ P.tube ∧
      Q.map '' RectSeam.offBottom ⊆ interior P.disk := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI c t u), D.raw.param.continuous.comp (affI_continuous c t)⟩
  have hψi : Function.Injective ψ := (D.raw.segment hne).injective.comp (affI_injective hct)
  have hψimage : Set.range ψ = D.raw.param '' Set.Icc c t := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI c t u, affI_mem_Icc hct.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hct hu
      exact ⟨v, by change D.raw.param (affI c t v) = D.raw.param u; rw [hv]⟩
  have hψR : Set.range ψ ⊆ D.raw.carrier := by
    rintro y ⟨u, rfl⟩
    exact Set.mem_range_self (affI c t u)
  obtain ⟨f, hfi, hbase, hFO, hR, hA, hexact, hinside⟩ :=
    EntryBand.exists_free_band P.patch hψi (hψimage ▸ P.source_frontier) hψR
      P.open_tube (hψimage ▸ P.source_tube) P.raw_frontier P.old_free
  rw [hψimage] at hexact
  exact ⟨⟨f, hfi, hbase, hexact, hR, hA⟩, hFO, hinside⟩

theorem straighten_pair (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s c t : unitInterval}
    (hsc : s < c) (hct : c < t) (B : PositiveBands.Data D s c)
    (P : ExtensionParent D (t := t) B) :
    ∃ B₁ : PositiveBands.Data D s c, ∃ B₂ : PositiveBands.Data D c t,
      ∃ F : C(GenusTwo.Disk, Space), ∃ b : Bool,
        Function.Injective F ∧ F ⟨0, by simp⟩ = D.raw.param c ∧
        (∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) ∧
        ∃ d₁ e₁ d₂ e₂ : unitInterval, 0 < d₁ ∧ 0 < e₁ ∧ 0 < d₂ ∧ 0 < e₂ ∧
          RectSeam.fiber B₁.map 1 '' Set.Icc (0 : unitInterval) d₁ =
            AxisNormal.curve F b '' Set.Icc (0 : unitInterval) e₁ ∧
          RectSeam.fiber B₂.map 0 '' Set.Icc (0 : unitInterval) d₂ =
            AxisNormal.curve F b '' Set.Icc (0 : unitInterval) e₂ := by
  obtain ⟨Q, hQO, hQI⟩ := whole_band D hne hct B P
  let g₁ := RectSeam.fiber B.map 1
  let g₂ := RectSeam.fiber Q.map 0
  have h0₁ : g₁ 0 = D.raw.param c := by
    change B.map (1, 0) = _
    rw [B.base, affI_one]
  have h0₂ : g₂ 0 = D.raw.param c := by
    change Q.map (0, 0) = _
    rw [Q.base, affI_zero]
  have hg₁ : Function.Injective g₁ := PositiveBands.normal_injective D B 1
  have hg₂ : Function.Injective g₂ := PositiveBands.normal_injective D Q 0
  have hc0 : (0 : unitInterval) < c := lt_of_le_of_lt s.2.1 hsc
  have hc1 : c < (1 : unitInterval) := lt_of_lt_of_le hct t.2.2
  have hxm : D.raw.param c ∉ marks := D.raw.avoids c hc0.ne' hc1.ne
  have hne₁ : D.raw.param c ≠ g₁ 1 := fun he ↦ zero_ne_one (hg₁ (h0₁.trans he))
  have hne₂ : D.raw.param c ≠ g₂ 1 := fun he ↦ zero_ne_one (hg₂ (h0₂.trans he))
  let O := ((P.neighborhood ∩ P.tube) ∩ marksᶜ) ∩
    (({g₁ 1} : Set Space)ᶜ ∩ ({g₂ 1} : Set Space)ᶜ)
  have hO : IsOpen O := ((P.open_neighborhood.inter P.open_tube).inter
    marks_finite.isClosed.isOpen_compl).inter
      (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
  have hsource : D.raw.param c ∈ P.tube := P.source_tube ⟨c, ⟨le_rfl, hct.le⟩, rfl⟩
  obtain ⟨F, hFi, hF0, hFO, hFR⟩ := Straight.exists_chart ht D.raw.toArc
    ⟨Set.mem_range_self c, hxm⟩ hO ⟨⟨⟨P.foot, hsource⟩, hxm⟩, hne₁, hne₂⟩
  have hfront : ∀ z, F z ∈ frontier P.disk ↔ z.1.im = 0 := fun z ↦
    (P.boundary_exact (F z) (hFO (Set.mem_range_self z)).1.1.1).trans (hFR z)
  obtain ⟨b, U, hU, hcU, _, hUI, hWE⟩ :=
    HalfWindow.chartHalfDisk_relative_neighborhood hJ P.patch hFi hfront
  obtain ⟨PW⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hWF : HalfWindow.chartHalfDisk F b ⊆ Set.range F := by
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  have hWO : HalfWindow.chartHalfDisk F b ⊆ P.tube := fun y hy ↦ (hFO (hWF hy)).1.1.2
  have hWm : Disjoint (HalfWindow.chartHalfDisk F b) marks :=
    Set.disjoint_left.mpr (fun y hy hm ↦ (hFO (hWF hy)).1.2 hm)
  have hWR : Disjoint D.raw.carrier (interior (HalfWindow.chartHalfDisk F b)) := by
    apply Set.disjoint_left.mpr
    intro y hyR hi
    have hyE := hWE (interior_subset hi)
    have hyO := hWO (interior_subset hi)
    exact (P.raw_frontier ⟨⟨hyR, hyE⟩, hyO⟩).2 (interior_mono hWE hi)
  have hWA : Disjoint a.toArc.interior (interior (HalfWindow.chartHalfDisk F b)) := by
    apply Set.disjoint_left.mpr
    intro y hyA hi
    exact Set.disjoint_left.mp P.old_free hyA
      ⟨interior_mono hWE hi, hWO (interior_subset hi)⟩
  have he₁ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior P.disk := by
    obtain ⟨ε, hε, hh⟩ := P.normal_entry
    exact ⟨ε, hε, fun u hu hle ↦ (hh u hu hle).1⟩
  have he₂ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior P.disk :=
    ⟨1, by norm_num, fun u hu _ ↦ hQI ⟨(0, u), hu.ne', rfl⟩⟩
  have hentry₁ := SharedWindow.entry_restrict g₁ hU ((hF0.trans h0₁.symm) ▸ hcU) hUI he₁
  have hentry₂ := SharedWindow.entry_restrict g₂ hU ((hF0.trans h0₂.symm) ▸ hcU) hUI he₂
  have h1₁ : g₁ 1 ∉ HalfWindow.chartHalfDisk F b := fun hy ↦ (hFO (hWF hy)).2.1 rfl
  have h1₂ : g₂ 1 ∉ HalfWindow.chartHalfDisk F b := fun hy ↦ (hFO (hWF hy)).2.2 rfl
  obtain ⟨H₁, hfix₁, d₁, e₁, hd₁, he₁, hn₁⟩ := AxisNormal.straighten hS hA hJ F hFi b
    PW hWm hWR hWA g₁ hg₁ (hF0.trans h0₁.symm) h1₁ hentry₁
  obtain ⟨H₂, hfix₂, d₂, e₂, hd₂, he₂, hn₂⟩ := AxisNormal.straighten hS hA hJ F hFi b
    PW hWm hWR hWA g₂ hg₂ (hF0.trans h0₂.symm) h1₂ hentry₂
  let B₁ := Transport.band D B (H₁.slice 1) (hfix₁ 1)
  let B₂ := Transport.band D Q (H₂.slice 1) (hfix₂ 1)
  rw [← Set.image_comp] at hn₁ hn₂
  exact ⟨B₁, B₂, F, b, hFi, hF0, hFR, d₁, e₁, d₂, e₂,
    hd₁, he₁, hd₂, he₂, hn₁, hn₂⟩

end Topo.MarkedSphere.ArcSurgerySideTaskMatching.Prepare
