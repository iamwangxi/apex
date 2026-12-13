import Topo.ArcSurgerySideBoundaryIsolation

/-! A common actual normal prefix supplies a joint neighborhood where the
two disk boundaries consist only of their bases and this single shared arc. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.SharedBoundary
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

theorem tail_excludes_start (g : C(unitInterval, Space)) (hg : Function.Injective g)
    {d : unitInterval} (hd : 0 < d) : g 0 ∉ g '' Set.Icc d 1 := by
  rintro ⟨u, hu, he⟩
  have hu0 : u = 0 := hg he
  exact hd.not_ge (hu.1.trans_eq hu0)

theorem prefix_contact (g γ : C(unitInterval, Space)) {d : unitInterval}
    (hγ : Set.range γ = g '' Set.Icc (0 : unitInterval) d) {y : Space}
    (hy : y ∉ g '' Set.Icc d 1) : y ∈ Set.range g ↔ y ∈ Set.range γ := by
  constructor
  · rintro ⟨u, hu⟩
    have hud : u < d := by
      by_contra hn
      exact hy ⟨u, ⟨not_lt.mp hn, u.2.2⟩, hu⟩
    exact hγ.symm ▸ ⟨u, ⟨u.2.1, hud.le⟩, hu⟩
  · intro h
    obtain ⟨u, _, hu⟩ := hγ ▸ h
    exact ⟨u, hu⟩

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem isolate (hJ : JordanSchoenflies) {s c t : unitInterval}
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (k : C(unitInterval, Space)) (hk : Function.Injective k)
    (hk0 : k 0 = RectSeam.fiber B₁.map 1 0)
    (hkg : Set.range k ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
      Set.range (RectSeam.fiber B₂.map 0)) :
    ∃ γ : C(unitInterval, Space), Function.Injective γ ∧ γ 0 = D.raw.param c ∧
      Set.range γ ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
        Set.range (RectSeam.fiber B₂.map 0) ∧
      ∃ U : Set Space, IsOpen U ∧ D.raw.param c ∈ U ∧
        (∀ y ∈ U, y ∈ frontier (Set.range B₁.map) ↔
          y ∈ B₁.map '' RectSeam.bottom ∪ Set.range γ) ∧
        (∀ y ∈ U, y ∈ frontier (Set.range B₂.map) ↔
          y ∈ B₂.map '' RectSeam.bottom ∪ Set.range γ) := by
  let g₁ := RectSeam.fiber B₁.map 1
  let g₂ := RectSeam.fiber B₂.map 0
  have hg₁ : Function.Injective g₁ := PositiveBands.normal_injective D B₁ 1
  have hg₂ : Function.Injective g₂ := PositiveBands.normal_injective D B₂ 0
  have h0₁ : g₁ 0 = D.raw.param c := by
    change B₁.map (1, 0) = _
    rw [B₁.base, affI_one]
  have h0₂ : g₂ 0 = D.raw.param c := by
    change B₂.map (0, 0) = _
    rw [B₂.base, affI_zero]
  obtain ⟨γ, d₁, d₂, hγi, hγ0, hd₁, _, hd₂, _, hγ₁, hγ₂⟩ :=
    PrefixCrop.short_common_prefix g₁ g₂ k hg₁ hg₂ hk hk0
      (hk0.trans (h0₁.trans h0₂.symm)) hkg
      (by norm_num : (0 : unitInterval) < 1) (by norm_num : (0 : unitInterval) < 1)
  obtain ⟨U₁, hU₁, hx₁, hf₁⟩ := BoundaryIsolation.endpoint_window hJ B₁.map B₁.injective 1 (Or.inr rfl)
  obtain ⟨U₂, hU₂, hx₂, hf₂⟩ := BoundaryIsolation.endpoint_window hJ B₂.map B₂.injective 0 (Or.inl rfl)
  let T₁ := g₁ '' Set.Icc d₁ 1
  let T₂ := g₂ '' Set.Icc d₂ 1
  have hT₁ : IsClosed T₁ := (isCompact_Icc.image g₁.continuous).isClosed
  have hT₂ : IsClosed T₂ := (isCompact_Icc.image g₂.continuous).isClosed
  let U := (U₁ ∩ U₂) ∩ (T₁ᶜ ∩ T₂ᶜ)
  refine ⟨γ, hγi, hγ0.trans h0₁, ?_, U,
    (hU₁.inter hU₂).inter (hT₁.isOpen_compl.inter hT₂.isOpen_compl), ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨v, _, hv⟩ := hγ₁ ▸ hy
    obtain ⟨u, _, hu⟩ := hγ₂ ▸ hy
    exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  · exact ⟨⟨h0₁ ▸ hx₁, h0₂ ▸ hx₂⟩,
      h0₁ ▸ tail_excludes_start g₁ hg₁ hd₁, h0₂ ▸ tail_excludes_start g₂ hg₂ hd₂⟩
  · intro y hy
    exact (hf₁ y hy.1.1).trans (or_congr Iff.rfl (prefix_contact g₁ γ hγ₁ hy.2.1))
  · intro y hy
    exact (hf₂ y hy.1.2).trans (or_congr Iff.rfl (prefix_contact g₂ γ hγ₂ hy.2.2))

end Topo.MarkedSphere.ArcSurgeryTaskSide.SharedBoundary
