import Topo.ArcSurgerySideActualStep

/-! The actual L-boundary certificate supplies the last local-intersection
field consumed by matched merging and complete-prefix rebanding. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.CornerAssembly
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem raw_free (hJ : JordanSchoenflies) {s t : unitInterval}
    (B : PositiveBands.Data D s t) : Disjoint D.raw.carrier (interior (Set.range B.map)) := by
  obtain ⟨_, hfront, _⟩ := PositiveBands.Data.disk_side D hJ B
  exact Set.disjoint_left.mpr (fun _ hyR hi ↦ (hfront ⟨hyR, interior_subset hi⟩).2 hi)

def matching (hJ : JordanSchoenflies) {s c t : unitInterval}
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (k : C(unitInterval, Space)) (hk : Function.Injective k)
    (hk0 : k 0 = RectSeam.fiber B₁.map 1 0)
    (hkg : Set.range k ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
      Set.range (RectSeam.fiber B₂.map 0))
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = D.raw.param c)
    (hR : ∀ z, z.1.im = 0 → F z ∈ D.raw.carrier)
    (hLfront : ∀ z, ‖z.1‖ < pmR →
      (F z ∈ frontier (Set.range B₁.map) ↔ CornerSeam.negativeL z))
    (hQfront : ∀ z, ‖z.1‖ < pmR →
      (F z ∈ frontier (Set.range B₂.map) ↔ CornerSeam.positiveL z))
    (hray : F '' {z : GenusTwo.Disk | ‖z.1‖ < pmR ∧ z.1.re = 0 ∧ 0 ≤ z.1.im} ⊆
      Set.range (RectSeam.fiber B₁.map 1)) : Assembly.Matching D B₁ B₂ := by
  let P₁ := Classical.choice (PositiveBands.Data.disk_side D hJ B₁).1
  let P₂ := Classical.choice (PositiveBands.Data.disk_side D hJ B₂).1
  let N := F '' {z : GenusTwo.Disk | ‖z.1‖ < pmR}
  have hN : IsOpen N := HalfWindow.small_round_image_open hJ hFi
  have hcN : D.raw.param c ∈ N := ⟨⟨0, by simp⟩, by simp [pmR], hF0⟩
  have hlocal : (Set.range B₁.map ∩ Set.range B₂.map) ∩ N ⊆
      Set.range (RectSeam.fiber B₁.map 1) := by
    rw [CornerSeam.local_intersection P₁ P₂ F hR
      (raw_free D hJ B₁) (raw_free D hJ B₂) hLfront hQfront]
    exact hray
  exact ⟨k, hk, hk0, hkg, N, hN, hcN, hlocal⟩

theorem advance (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c) (hct : c < t)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (k : C(unitInterval, Space)) (hk : Function.Injective k)
    (hk0 : k 0 = RectSeam.fiber B₁.map 1 0)
    (hkg : Set.range k ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
      Set.range (RectSeam.fiber B₂.map 0))
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = D.raw.param c)
    (hR : ∀ z, z.1.im = 0 → F z ∈ D.raw.carrier)
    (hLfront : ∀ z, ‖z.1‖ < pmR →
      (F z ∈ frontier (Set.range B₁.map) ↔ CornerSeam.negativeL z))
    (hQfront : ∀ z, ‖z.1‖ < pmR →
      (F z ∈ frontier (Set.range B₂.map) ↔ CornerSeam.positiveL z))
    (hray : F '' {z : GenusTwo.Disk | ‖z.1‖ < pmR ∧ z.1.re = 0 ∧ 0 ≤ z.1.im} ⊆
      Set.range (RectSeam.fiber B₁.map 1)) : Nonempty (PositiveBands.Data D s t) :=
  Assembly.advance_matched D hJ hne hsc hct B₁ B₂
    (matching D hJ B₁ B₂ k hk hk0 hkg F hFi hF0 hR hLfront hQfront hray)

end Topo.MarkedSphere.ArcSurgeryTaskSide.CornerAssembly
