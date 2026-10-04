import Topo.ArcSurgerySideNextBand

/-! Actual normals which enter one selected parent disk have a smaller
common window with both endpoints outside, even for merely initial entry. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.SharedWindow
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

theorem entry_restrict {E W U : Set Space} (g : C(unitInterval, Space))
    (hU : IsOpen U) (h0 : g 0 ∈ U) (hUI : U ∩ interior E ⊆ interior W)
    (hentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior E) :
    ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior W := by
  obtain ⟨ε₁, hε₁, hinside⟩ := hentry
  obtain ⟨ε₂, hε₂, hsmall⟩ := NormalEntry.initial_open_segment g hU h0
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro t ht0 htε
  exact hUI ⟨hsmall t ((htε.trans_le (min_le_right _ _)).le),
    hinside t ht0 (htε.trans_le (min_le_left _ _))⟩

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem exists_window (ht : RelativeTameness) (hJ : JordanSchoenflies)
    {c : unitInterval} (hcm : D.raw.param c ∉ marks)
    (hcut : D.raw.param c ≠ w.param D.time)
    {E U : Set Space} (P : DiskPatch E) (hU : IsOpen U) (hcU : D.raw.param c ∈ U)
    (hboundary : ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier)
    (hm : Disjoint E marks) (hR : Disjoint D.raw.carrier (interior E))
    (hA : Disjoint a.toArc.interior (interior E))
    (g₁ g₂ : C(unitInterval, Space)) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (h0₁ : g₁ 0 = D.raw.param c) (h0₂ : g₂ 0 = D.raw.param c)
    (hentry₁ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior E)
    (hentry₂ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior E) :
    ∃ W : Set Space, ∃ _P : DiskPatch W,
      Disjoint W marks ∧ Disjoint D.raw.carrier (interior W) ∧
      Disjoint a.toArc.interior (interior W) ∧ g₁ 0 ∈ frontier W ∧
      g₁ 1 ∉ W ∧ g₂ 1 ∉ W ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₁ u ∈ interior W) ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior W) := by
  have hne₁ : D.raw.param c ≠ g₁ 1 := by
    intro he
    exact zero_ne_one (hg₁ (h0₁.trans he))
  have hne₂ : D.raw.param c ≠ g₂ 1 := by
    intro he
    exact zero_ne_one (hg₂ (h0₂.trans he))
  let O : Set Space := (U ∩ ({g₁ 1} : Set Space)ᶜ) ∩ ({g₂ 1} : Set Space)ᶜ
  have hO : IsOpen O := (hU.inter isClosed_singleton.isOpen_compl).inter
    isClosed_singleton.isOpen_compl
  obtain ⟨F, hFi, hF0, hFO, hFR, _⟩ := OrdinaryWindow.free_chart D ht
    (Set.mem_range_self c) hcm hcut hO ⟨⟨hcU, hne₁⟩, hne₂⟩
  have hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0 :=
    fun z ↦ (hboundary (F z) (hFO (Set.mem_range_self z)).1.1).trans (hFR z)
  obtain ⟨b, V, hV, hcV, _, hVI, hWE⟩ :=
    HalfWindow.chartHalfDisk_relative_neighborhood hJ P hFi hfront
  obtain ⟨PW⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hWF : HalfWindow.chartHalfDisk F b ⊆ Set.range F := by
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  refine ⟨HalfWindow.chartHalfDisk F b, PW, hm.mono_left hWE,
    hR.mono_right (interior_mono hWE), hA.mono_right (interior_mono hWE), ?_,
    (fun hy ↦ (hFO (hWF hy)).1.2 rfl), (fun hy ↦ (hFO (hWF hy)).2 rfl), ?_, ?_⟩
  · rw [h0₁, ← hF0]
    exact HalfWindow.chartHalfDisk_center_frontier hJ hFi b
  · exact entry_restrict g₁ hV ((hF0.trans h0₁.symm) ▸ hcV) hVI hentry₁
  · exact entry_restrict g₂ hV ((hF0.trans h0₂.symm) ▸ hcV) hVI hentry₂

end Topo.MarkedSphere.ArcSurgeryTaskSide.SharedWindow
