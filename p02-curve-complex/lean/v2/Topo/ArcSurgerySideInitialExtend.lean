import Topo.ArcSurgerySideInitialMatch

/-! Complete prescribed backwards extensions in an exhibited free raw chart. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.InitialExtend
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

theorem select_side_at (hJ : JordanSchoenflies) {R : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0)
    (g : C(unitInterval, Space))
    (h0 : g 0 ∈ F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2})
    (hg : ∀ u, 0 < u → g u ∉ R) :
    ∃ b : Bool, ∃ ε : unitInterval, 0 < ε ∧
      ∀ u, 0 < u → u ≤ ε → g u ∈ interior (HalfWindow.chartHalfDisk F b) := by
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  obtain ⟨ε, hε, hprefix⟩ := NormalEntry.initial_open_segment g hU h0
  let S := g '' Set.Ioc (0 : unitInterval) ε
  have hpre : IsPreconnected S := isPreconnected_Ioc.image g g.continuous.continuousOn
  have hcover : S ⊆ interior (HalfWindow.chartHalfDisk F true) ∪
      interior (HalfWindow.chartHalfDisk F false) := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨z, hz, he⟩ := hprefix u hu.2
    have him : z.1.im ≠ 0 := fun h ↦ hg u hu.1 (he ▸ (hFR z).mpr h)
    rcases lt_or_gt_of_ne him with hn | hp
    · right
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, by change 0 < -z.1.im; linarith⟩, he⟩
    · left
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, hp⟩, he⟩
  rcases hpre.subset_or_subset isOpen_interior isOpen_interior
      (NormalEntry.half_interiors_disjoint hJ hFi) hcover with hp | hn
  · exact ⟨true, ε, hε, fun u hu hεu ↦ hp ⟨u, ⟨hu, hεu⟩, rfl⟩⟩
  · exact ⟨false, ε, hε, fun u hu hεu ↦ hn ⟨u, ⟨hu, hεu⟩, rfl⟩⟩

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- The existing right band selects the side, but the whole prescribed left
interval is rebuilt and joined in one step. -/
theorem prepend_chart (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s c t : unitInterval}
    (hsc : s < c) (hct : c < t) (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : D.raw.param c ≠ w.param D.time) (B : PositiveBands.Data D c t)
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFm : Disjoint (Set.range F) marks)
    (hFR : ∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0)
    (hOld : a.toArc.interior ∩ Set.range F ⊆ D.raw.carrier)
    (hsource : D.raw.param '' Set.Icc s c ⊆
      F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) :
    Nonempty (PositiveBands.Data D s t) := by
  let g₂ := RectSeam.fiber B.map 0
  have h0₂ : g₂ 0 = D.raw.param c := by
    change B.map (0, 0) = _
    rw [B.base, affI_zero]
  obtain ⟨b, ε, hε, hentry₂⟩ := select_side_at hJ F hFi hFR g₂
    (h0₂ ▸ hsource ⟨c, ⟨hsc.le, le_rfl⟩, rfl⟩)
    (fun u hu ↦ (PositiveBands.normal_free D B 0 hu.ne').1)
  let E := HalfWindow.chartHalfDisk F b
  obtain ⟨P⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hEF : E ⊆ Set.range F := by
    change HalfWindow.chartHalfDisk F b ⊆ Set.range F
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  have hR : Disjoint D.raw.carrier (interior E) := by
    change Disjoint D.raw.carrier (interior (HalfWindow.chartHalfDisk F b))
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have him := (hFR z).mp hy
    have hh := hz.2
    cases b <;> simp [HalfWindow.height, him] at hh
  have hOldFree : Disjoint a.toArc.interior (interior E) :=
    Set.disjoint_left.mpr (fun y hy hi ↦
      Set.disjoint_left.mp hR (hOld ⟨hy, hEF (interior_subset hi)⟩) hi)
  have hsourceFront : D.raw.param '' Set.Icc s c ⊆ frontier E := by
    intro y hy
    exact NextBand.source_frontier D hJ hFi b hFR
      ⟨by obtain ⟨u, _, rfl⟩ := hy; exact Set.mem_range_self u, hsource hy⟩
  obtain ⟨L, _, hLI⟩ := NextBand.of_disk D hne hsc P hsourceFront hR hOldFree
  let g₁ := RectSeam.fiber L.map 1
  have h0₁ : g₁ 0 = D.raw.param c := by
    change L.map (1, 0) = _
    rw [L.base, affI_one]
  have hentry₁ : ∃ η : unitInterval, 0 < η ∧ ∀ u, 0 < u → u < η →
      g₁ u ∈ interior E := by
    refine ⟨1, by norm_num, ?_⟩
    intro u hu _
    exact hLI ⟨(1, u), hu.ne', rfl⟩
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  have hcU : D.raw.param c ∈ U := hsource ⟨c, ⟨hsc.le, le_rfl⟩, rfl⟩
  obtain ⟨W, PW, hWm, hWR, hWA, h0W, h1₁, h1₂, he₁, he₂⟩ :=
    SharedWindow.exists_window D ht hJ (D.raw.avoids c hc0.ne' hc1.ne) hcut P hU hcU
      (NextBand.round_boundary D hJ hFi b hFR) (hFm.mono_left hEF) hR hOldFree
      g₁ g₂ (PositiveBands.normal_injective D L 1) (PositiveBands.normal_injective D B 0)
      h0₁ h0₂ hentry₁ ⟨ε, hε, fun u hu hεu ↦ hentry₂ u hu hεu.le⟩
  obtain ⟨τ₁, τ₂, _, _, k, H, hki, hk0, _, _, _, hfix, hmeet, _⟩ :=
    NormalMatch.align hS hA PW hWm hWR hWA g₁ g₂
      (PositiveBands.normal_injective D L 1) (PositiveBands.normal_injective D B 0)
      (h0₁.trans h0₂.symm) h0W h1₁ h1₂ he₁ he₂
  let L' := Transport.band D L (H.slice 1) (hfix 1)
  have hk0' : k 0 = RectSeam.fiber L'.map 1 0 := by
    rw [Transport.band_fiber]
    rw [h0₁]
    rw [hfix 1 _ (Or.inl (Set.mem_range_self c))]
    exact hk0.trans h0₁
  have hkg : Set.range k ⊆ Set.range (RectSeam.fiber L'.map 1) ∩
      Set.range (RectSeam.fiber B.map 0) := by
    intro y hy
    obtain ⟨⟨z, ⟨u, _, huz⟩, hzy⟩, v, _, hvy⟩ := hmeet.symm ▸ hy
    exact ⟨⟨u, (congrArg (H.slice 1) huz).trans hzy⟩, ⟨v, hvy⟩⟩
  obtain ⟨M⟩ := InitialMatch.matching D hJ hne hsc L' B k hki hk0' hkg
  exact Assembly.advance_matched D hJ hne hsc hct L' B M

end Topo.MarkedSphere.ArcSurgerySideSplit.InitialExtend
