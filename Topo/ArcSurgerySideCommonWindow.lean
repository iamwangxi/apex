import Topo.ArcSurgerySideNormalMatch

/-! Two cooriented exhibited boundary charts supply a real common half-window
and actual entry of both normal curves into it. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.CommonWindow
open ClassicalInputs HatcherSurgery Topo.PLBigonSurgery

theorem exists_window (hJ : JordanSchoenflies) {E₁ E₂ R A : Set Space}
    (P₁ : DiskPatch E₁) (P₂ : DiskPatch E₂) (F : C(GenusTwo.Disk, Space))
    (hFi : Function.Injective F) (hFm : Disjoint (Set.range F) marks)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0)
    (hF₁ : ∀ z, F z ∈ frontier E₁ ↔ z.1.im = 0)
    (hF₂ : ∀ z, F z ∈ frontier E₂ ↔ z.1.im = 0)
    (hoverlap : ∃ z : GenusTwo.Disk, ‖z.1‖ < 1 ∧ F z ∈ interior E₁ ∩ interior E₂)
    (hOld : Disjoint A (interior E₁))
    (g₁ g₂ : C(unitInterval, Space)) (h0₁ : F ⟨0, by simp⟩ = g₁ 0)
    (h0₂ : F ⟨0, by simp⟩ = g₂ 0) (h1₁ : g₁ 1 ∉ Set.range F) (h1₂ : g₂ 1 ∉ Set.range F)
    (hg₁ : ∀ t, 0 < t → g₁ t ∈ interior E₁)
    (hg₂ : ∀ t, 0 < t → g₂ t ∈ interior E₂) :
    ∃ W : Set Space, ∃ _P : DiskPatch W, W ⊆ E₁ ∩ E₂ ∧ Disjoint W marks ∧
      Disjoint R (interior W) ∧ Disjoint A (interior W) ∧
      g₁ 0 ∈ frontier W ∧ g₁ 1 ∉ W ∧ g₂ 1 ∉ W ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g₁ t ∈ interior W) ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g₂ t ∈ interior W) := by
  obtain ⟨b₁, hs₁⟩ := Connection.boundary_chart_side hJ P₁ F hFi hF₁
  obtain ⟨b₂, hs₂⟩ := Connection.boundary_chart_side hJ P₂ F hFi hF₂
  obtain ⟨z, hz, hz₁, hz₂⟩ := hoverlap
  have hb : b₁ = b₂ := by
    have h₁ := (hs₁ z hz).1.mp hz₁
    have h₂ := (hs₂ z hz).1.mp hz₂
    cases b₁ <;> cases b₂ <;> simp_all
    all_goals linarith
  subst b₂
  have hhalf₁ : F '' Connection.horizontalHalf b₁ ⊆ interior E₁ := by
    rintro y ⟨u, hu, rfl⟩
    exact (hs₁ u hu.1).1.mpr hu.2
  have hhalf₂ : F '' Connection.horizontalHalf b₁ ⊆ interior E₂ := by
    rintro y ⟨u, hu, rfl⟩
    exact (hs₂ u hu.1).1.mpr hu.2
  let W := HalfWindow.chartHalfDisk F b₁
  obtain ⟨P⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b₁
  have hWE₁ : W ⊆ E₁ := HalfWindow.chartHalfDisk_subset_side P₁ F b₁ hF₁ hhalf₁
  have hWE₂ : W ⊆ E₂ := HalfWindow.chartHalfDisk_subset_side P₂ F b₁ hF₂ hhalf₂
  have hWR : Disjoint R (interior W) := by
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro y hyR ⟨u, hu, rfl⟩
    have him := (hFR u).mp hyR
    have hh := hu.2
    cases b₁ <;> simp [HalfWindow.height, him] at hh
  let U := F '' {u : GenusTwo.Disk | ‖u.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  have hU₁ : U ∩ interior E₁ ⊆ interior W := by
    rintro y ⟨⟨u, hu, rfl⟩, hy⟩
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    have hh := (hs₁ u (hu.trans (by norm_num))).1.mp hy
    cases b₁ <;> simp only [HalfWindow.height, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
    · linarith
    · exact hh
  have hU₂ : U ∩ interior E₂ ⊆ interior W := by
    rintro y ⟨⟨u, hu, rfl⟩, hy⟩
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    have hh := (hs₂ u (hu.trans (by norm_num))).1.mp hy
    cases b₁ <;> simp only [HalfWindow.height, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
    · linarith
    · exact hh
  have hWF : W ⊆ Set.range F := by
    change HalfWindow.chartHalfDisk F b₁ ⊆ Set.range F
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨u, _, rfl⟩
    exact Set.mem_range_self u
  have hcenter : F ⟨0, by simp⟩ ∈ U := ⟨⟨0, by simp⟩, by simp, rfl⟩
  have hentry₁ := HalfWindow.entry_from_relative_neighborhood g₁ hU (h0₁ ▸ hcenter) hU₁ hg₁
  have hentry₂ := HalfWindow.entry_from_relative_neighborhood g₂ hU (h0₂ ▸ hcenter) hU₂ hg₂
  refine ⟨W, P, fun y hy ↦ ⟨hWE₁ hy, hWE₂ hy⟩,
    HalfWindow.chartHalfDisk_no_marks b₁ hFm, hWR,
    hOld.mono_right (interior_mono hWE₁), ?_,
    (fun hy ↦ h1₁ (hWF hy)), (fun hy ↦ h1₂ (hWF hy)), hentry₁, hentry₂⟩
  rw [← h0₁]
  exact HalfWindow.chartHalfDisk_center_frontier hJ hFi b₁

end Topo.MarkedSphere.ArcSurgeryTaskSide.CommonWindow
