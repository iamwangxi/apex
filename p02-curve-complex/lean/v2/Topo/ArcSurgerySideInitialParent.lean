import Topo.ArcSurgerySideInitialExtend

/-! Prescribed prepend from an actual parent, allowing its marked initial endpoint. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.InitialParent
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem window (ht : RelativeTameness) (hJ : JordanSchoenflies)
    {c : unitInterval} (hcm : D.raw.param c ∉ marks)
    (hcut : D.raw.param c ≠ w.param D.time)
    {E U O : Set Space} (P : DiskPatch E)
    (hU : IsOpen U) (hcU : D.raw.param c ∈ U)
    (hboundary : ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier)
    (hO : IsOpen O) (hcO : D.raw.param c ∈ O)
    (hraw : (D.raw.carrier ∩ E) ∩ O ⊆ frontier E)
    (hOld : Disjoint a.toArc.interior (interior E ∩ O))
    (g₁ g₂ : C(unitInterval, Space)) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (h0₁ : g₁ 0 = D.raw.param c) (h0₂ : g₂ 0 = D.raw.param c)
    (he₁ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior E)
    (he₂ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior E) :
    ∃ W : Set Space, ∃ _P : DiskPatch W,
      Disjoint W marks ∧ Disjoint D.raw.carrier (interior W) ∧
      Disjoint a.toArc.interior (interior W) ∧ g₁ 0 ∈ frontier W ∧
      g₁ 1 ∉ W ∧ g₂ 1 ∉ W ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior W) ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior W) := by
  have hn₁ : D.raw.param c ≠ g₁ 1 := fun h ↦ zero_ne_one (hg₁ (h0₁.trans h))
  have hn₂ : D.raw.param c ≠ g₂ 1 := fun h ↦ zero_ne_one (hg₂ (h0₂.trans h))
  let V₀ := ((U ∩ O) ∩ marksᶜ) ∩ (({g₁ 1} : Set Space)ᶜ ∩ ({g₂ 1} : Set Space)ᶜ)
  have hV₀ : IsOpen V₀ := ((hU.inter hO).inter marks_finite.isClosed.isOpen_compl).inter
    (isClosed_singleton.isOpen_compl.inter isClosed_singleton.isOpen_compl)
  obtain ⟨F, hFi, hF0, hFO, hFR, _⟩ := OrdinaryWindow.free_chart D ht
    (Set.mem_range_self c) hcm hcut hV₀ ⟨⟨⟨hcU, hcO⟩, hcm⟩, hn₁, hn₂⟩
  have hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0 :=
    fun z ↦ (hboundary _ (hFO (Set.mem_range_self z)).1.1.1).trans (hFR z)
  obtain ⟨b, V, hV, hcV, _, hVI, hWE⟩ :=
    HalfWindow.chartHalfDisk_relative_neighborhood hJ P hFi hfront
  obtain ⟨PW⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hWF : HalfWindow.chartHalfDisk F b ⊆ Set.range F := by
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  have hWO : HalfWindow.chartHalfDisk F b ⊆ O :=
    fun y hy ↦ (hFO (hWF hy)).1.1.2
  have hWm : Disjoint (HalfWindow.chartHalfDisk F b) marks :=
    Set.disjoint_left.mpr (fun y hy hm ↦ (hFO (hWF hy)).1.2 hm)
  have hWR : Disjoint D.raw.carrier (interior (HalfWindow.chartHalfDisk F b)) :=
    Set.disjoint_left.mpr (fun y hy hi ↦
      (hraw ⟨⟨hy, hWE (interior_subset hi)⟩, hWO (interior_subset hi)⟩).2
        (interior_mono hWE hi))
  have hWA : Disjoint a.toArc.interior (interior (HalfWindow.chartHalfDisk F b)) :=
    Set.disjoint_left.mpr (fun y hy hi ↦ Set.disjoint_left.mp hOld hy
      ⟨interior_mono hWE hi, hWO (interior_subset hi)⟩)
  refine ⟨HalfWindow.chartHalfDisk F b, PW, hWm, hWR, hWA, ?_,
    (fun hy ↦ (hFO (hWF hy)).2.1 rfl), (fun hy ↦ (hFO (hWF hy)).2.2 rfl), ?_, ?_⟩
  · rw [h0₁, ← hF0]
    exact HalfWindow.chartHalfDisk_center_frontier hJ hFi b
  · exact SharedWindow.entry_restrict g₁ hV ((hF0.trans h0₁.symm) ▸ hcV) hVI he₁
  · exact SharedWindow.entry_restrict g₂ hV ((hF0.trans h0₂.symm) ▸ hcV) hVI he₂

theorem prepend (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s c t : unitInterval}
    (hsc : s < c) (hct : c < t) (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : D.raw.param c ≠ w.param D.time) (B : PositiveBands.Data D c t)
    {E U O : Set Space} (P : DiskPatch E)
    (hU : IsOpen U) (hcU : D.raw.param c ∈ U)
    (hboundary : ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier)
    (hO : IsOpen O) (hsourceO : D.raw.param '' Set.Icc s c ⊆ O)
    (hsourceE : D.raw.param '' Set.Icc s c ⊆ frontier E)
    (hraw : (D.raw.carrier ∩ E) ∩ O ⊆ frontier E)
    (hOld : Disjoint a.toArc.interior (interior E ∩ O))
    (hentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε →
      RectSeam.fiber B.map 0 u ∈ interior E) : Nonempty (PositiveBands.Data D s t) := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI s c u), D.raw.param.continuous.comp (affI_continuous s c)⟩
  have hψ : Function.Injective ψ := (D.raw.segment hne).injective.comp (affI_injective hsc)
  have himage : Set.range ψ = D.raw.param '' Set.Icc s c := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI s c u, affI_mem_Icc hsc.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hsc hu
      exact ⟨v, by change D.raw.param (affI s c v) = _; rw [hv]⟩
  have hψR : Set.range ψ ⊆ D.raw.carrier := by
    rintro y ⟨u, rfl⟩
    exact Set.mem_range_self _
  obtain ⟨f, hfi, hbase, _, hbottom, hfree, hexact, hinside⟩ :=
    EntryBand.exists_free_band P hψ (himage ▸ hsourceE) hψR hO
      (himage ▸ hsourceO) hraw hOld
  rw [himage] at hexact
  let L : PositiveBands.Data D s c := ⟨f, hfi, hbase, hexact, hbottom, hfree⟩
  let g₁ := RectSeam.fiber L.map 1
  let g₂ := RectSeam.fiber B.map 0
  have h0₁ : g₁ 0 = D.raw.param c := by
    change L.map (1, 0) = _
    rw [L.base, affI_one]
  have h0₂ : g₂ 0 = D.raw.param c := by
    change B.map (0, 0) = _
    rw [B.base, affI_zero]
  have he₁ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior E := by
    refine ⟨1, by norm_num, ?_⟩
    intro u hu _
    exact hinside ⟨(1, u), hu.ne', rfl⟩
  obtain ⟨W, PW, hWm, hWR, hWA, h0W, h1₁, h1₂, he₁', he₂'⟩ :=
    window D ht hJ (D.raw.avoids c hc0.ne' hc1.ne) hcut P hU hcU hboundary hO
      (hsourceO ⟨c, ⟨hsc.le, le_rfl⟩, rfl⟩) hraw hOld g₁ g₂
      (PositiveBands.normal_injective D L 1) (PositiveBands.normal_injective D B 0)
      h0₁ h0₂ he₁ hentry
  obtain ⟨τ₁, τ₂, _, _, k, H, hki, hk0, _, _, _, hfix, hmeet, _⟩ :=
    NormalMatch.align hS hA PW hWm hWR hWA g₁ g₂
      (PositiveBands.normal_injective D L 1) (PositiveBands.normal_injective D B 0)
      (h0₁.trans h0₂.symm) h0W h1₁ h1₂ he₁' he₂'
  let L' := Transport.band D L (H.slice 1) (hfix 1)
  have hk0' : k 0 = RectSeam.fiber L'.map 1 0 := by
    rw [Transport.band_fiber, h0₁, hfix 1 _ (Or.inl (Set.mem_range_self c))]
    exact hk0.trans h0₁
  have hkg : Set.range k ⊆ Set.range (RectSeam.fiber L'.map 1) ∩
      Set.range (RectSeam.fiber B.map 0) := by
    intro y hy
    obtain ⟨⟨z, ⟨u, _, huz⟩, hzy⟩, v, _, hvy⟩ := hmeet.symm ▸ hy
    exact ⟨⟨u, (congrArg (H.slice 1) huz).trans hzy⟩, ⟨v, hvy⟩⟩
  obtain ⟨M⟩ := InitialMatch.matching D hJ hne hsc L' B k hki hk0' hkg
  exact Assembly.advance_matched D hJ hne hsc hct L' B M

end Topo.MarkedSphere.ArcSurgerySideSplit.InitialParent
