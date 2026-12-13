import Topo.ArcSurgerySideTrimPair

/-! Choose the actual side of a second parent disk matching the first.
The complementary disk is supplied by the frozen Jordan input. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Selection
open ClassicalInputs HatcherSurgery Topo.PLBigonSurgery

theorem matching_parent (hJ : JordanSchoenflies) {E₁ E₂ : Set Space}
    (P₁ : DiskPatch E₁) (P₂ : DiskPatch E₂) (F : C(GenusTwo.Disk, Space))
    (hFi : Function.Injective F)
    (hF₁ : ∀ z, F z ∈ frontier E₁ ↔ z.1.im = 0)
    (hF₂ : ∀ z, F z ∈ frontier E₂ ↔ z.1.im = 0) :
    ∃ E₃ : Set Space, ∃ _P₃ : DiskPatch E₃,
      (E₃ = E₂ ∨ E₃ = (interior E₂)ᶜ) ∧ frontier E₃ = frontier E₂ ∧
      ∃ z : GenusTwo.Disk, ‖z.1‖ < 1 ∧ F z ∈ interior E₁ ∩ interior E₃ := by
  obtain ⟨b₁, hs₁⟩ := Connection.boundary_chart_side hJ P₁ F hFi hF₁
  obtain ⟨b₂, hs₂⟩ := Connection.boundary_chart_side hJ P₂ F hFi hF₂
  let z := HalfWindow.legDisk b₁ mid
  have hzn : ‖z.1‖ < 1 := by
    rw [HalfWindow.legDisk_norm]
    norm_num [mid]
  have hzheight : 0 < HalfWindow.height b₁ z.1 := by
    rw [HalfWindow.legDisk_height]
    norm_num [mid]
  have hzsector : if b₁ then 0 < z.1.im else z.1.im < 0 := by
    cases b₁ <;> simpa [HalfWindow.height] using hzheight
  have hinside₁ : F z ∈ interior E₁ := (hs₁ z hzn).1.mpr hzsector
  by_cases hb : b₁ = b₂
  · refine ⟨E₂, P₂, Or.inl rfl, rfl, z, hzn, hinside₁, ?_⟩
    apply (hs₂ z hzn).1.mpr
    simpa only [hb] using hzsector
  · obtain ⟨E₃, ⟨P₃⟩, hE₃, hI₃, hF₃⟩ := exists_complement_patch hJ P₂
    have hnot : F z ∉ E₂ := by
      intro he
      have hh := (hs₂ z hzn).2.mp he
      cases b₁ <;> cases b₂ <;> simp_all
      all_goals linarith
    refine ⟨E₃, P₃, Or.inr hE₃, hF₃, z, hzn, hinside₁, ?_⟩
    rw [hI₃]
    exact hnot

end Topo.MarkedSphere.ArcSurgeryTaskSide.Selection
