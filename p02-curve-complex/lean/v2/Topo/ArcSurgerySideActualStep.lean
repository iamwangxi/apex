import Topo.ArcSurgerySideTransport

/-! Ordinary same-side choice and supported normal matching are supplied
from the geometric inputs for the actual current prefix band. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.ActualStep
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem ordinary_matched_normals (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s c : unitInterval}
    (B : PositiveBands.Data D s c) (hc0 : 0 < c) (hc1 : c < 1)
    (hcut : D.raw.param c ≠ w.param D.time) :
    ∃ t : unitInterval, c < t ∧ ∃ Q : PositiveBands.Data D c t,
      ∃ B' : PositiveBands.Data D s c, ∃ H : AmbientIsotopy marks,
        B'.map = (Transport.motion (H.slice 1)).comp B.map ∧
        (∀ u x, x ∈ D.raw.carrier ∪ a.toArc.interior → H.slice u x = x) ∧
        ∃ ℓ : C(unitInterval, Space), Function.Injective ℓ ∧ ℓ 0 = D.raw.param c ∧
          Set.range ℓ ⊆ Set.range (RectSeam.fiber B'.map 1) ∩
            Set.range (RectSeam.fiber Q.map 0) ∧
          Disjoint (Set.range ℓ \ {ℓ 0, ℓ 1}) (D.raw.carrier ∪ a.toArc.interior) := by
  obtain ⟨t, hct, Q, E, P, hm, hR, hOld, hfoot, _, hentry₁, _, hQI,
    U, hU, hcU, hboundary⟩ := NextBand.ordinary D ht hJ hne B hc0 hc1 hcut
  let g₁ := RectSeam.fiber B.map 1
  let g₂ := RectSeam.fiber Q.map 0
  have hg₁ : Function.Injective g₁ := PositiveBands.normal_injective D B 1
  have hg₂ : Function.Injective g₂ := PositiveBands.normal_injective D Q 0
  have h0₁ : g₁ 0 = D.raw.param c := by
    change B.map (1, 0) = _
    rw [B.base, affI_one]
  have h0₂ : g₂ 0 = D.raw.param c := by
    change Q.map (0, 0) = _
    rw [Q.base, affI_zero]
  have hentry₂ : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε → g₂ u ∈ interior E := by
    refine ⟨1, by norm_num, ?_⟩
    intro u hu _
    exact hQI ⟨(0, u), hu.ne', rfl⟩
  obtain ⟨W, PW, hWm, hWR, hWA, h0W, h1₁, h1₂, he₁, he₂⟩ :=
    SharedWindow.exists_window D ht hJ (D.raw.avoids c hc0.ne' hc1.ne) hcut P
      hU hcU hboundary hm hR hOld g₁ g₂ hg₁ hg₂ h0₁ h0₂ hentry₁ hentry₂
  obtain ⟨τ₁, τ₂, _, _, ℓ, H, hℓi, hℓ0, _, _, _, hfix, hmeet, hfree⟩ :=
    NormalMatch.align hS hA PW hWm hWR hWA g₁ g₂ hg₁ hg₂
      (h0₁.trans h0₂.symm) h0W h1₁ h1₂ he₁ he₂
  let B' := Transport.band D B (H.slice 1) (hfix 1)
  refine ⟨t, hct, Q, B', H, rfl, hfix, ℓ, hℓi, hℓ0.trans h0₁, ?_, hfree⟩
  intro y hy
  have hh : y ∈ (H.slice 1 '' (g₁ '' Set.Icc (0 : unitInterval) τ₁)) ∩
      (g₂ '' Set.Icc (0 : unitInterval) τ₂) := hmeet.symm ▸ hy
  obtain ⟨z, ⟨u, _, huz⟩, hzy⟩ := hh.1
  obtain ⟨v, _, hvy⟩ := hh.2
  refine ⟨⟨u, ?_⟩, ⟨v, hvy⟩⟩
  change H.slice 1 (g₁ u) = y
  exact (congrArg (H.slice 1) huz).trans hzy

end Topo.MarkedSphere.ArcSurgeryTaskSide.ActualStep
