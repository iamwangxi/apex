import Topo.ArcSurgeryMatchingContact

/-! Actual common L-frontiers from two exact transverse prefixes. All
nonincident edges and raw/normal tails are separated by closed sets. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideTaskMatching.Corner
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem matching_of_prefixes (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c) (hct : c < t)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = D.raw.param c)
    (hFR : ∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) (b : Bool)
    (d₁ e₁ d₂ e₂ : unitInterval) (hd₁ : 0 < d₁) (he₁ : 0 < e₁)
    (hd₂ : 0 < d₂) (he₂ : 0 < e₂)
    (hn₁ : RectSeam.fiber B₁.map 1 '' Set.Icc (0 : unitInterval) d₁ =
      AxisNormal.curve F b '' Set.Icc (0 : unitInterval) e₁)
    (hn₂ : RectSeam.fiber B₂.map 0 '' Set.Icc (0 : unitInterval) d₂ =
      AxisNormal.curve F b '' Set.Icc (0 : unitInterval) e₂) :
    Nonempty (Assembly.Matching D B₁ B₂) := by
  have hei : Function.Injective D.raw.param := (D.raw.segment hne).injective
  obtain ⟨G, hGi, hG0, hGR, hpref, hcurve⟩ :=
    Contact.orient D.raw.param hei c F hFi hF0 hFR b
  rw [← hcurve] at hn₁ hn₂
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
  obtain ⟨U₁, hU₁, hx₁, hf₁⟩ :=
    BoundaryIsolation.endpoint_window hJ B₁.map B₁.injective 1 (Or.inr rfl)
  obtain ⟨U₂, hU₂, hx₂, hf₂⟩ :=
    BoundaryIsolation.endpoint_window hJ B₂.map B₂.injective 0 (Or.inl rfl)
  change g₁ 0 ∈ U₁ at hx₁
  change g₂ 0 ∈ U₂ at hx₂
  rw [h0₁] at hx₁
  rw [h0₂] at hx₂
  let T₁ := g₁ '' Set.Icc d₁ 1
  let T₂ := g₂ '' Set.Icc d₂ 1
  let L := D.raw.param '' Set.Icc (0 : unitInterval) s
  let R := D.raw.param '' Set.Icc t 1
  have hT₁ : IsClosed T₁ := (isCompact_Icc.image g₁.continuous).isClosed
  have hT₂ : IsClosed T₂ := (isCompact_Icc.image g₂.continuous).isClosed
  have hL : IsClosed L := (isCompact_Icc.image D.raw.param.continuous).isClosed
  have hR : IsClosed R := (isCompact_Icc.image D.raw.param.continuous).isClosed
  have hxT₁ : D.raw.param c ∉ T₁ := h0₁ ▸ SharedBoundary.tail_excludes_start g₁ hg₁ hd₁
  have hxT₂ : D.raw.param c ∉ T₂ := h0₂ ▸ SharedBoundary.tail_excludes_start g₂ hg₂ hd₂
  have hxL : D.raw.param c ∉ L := by
    rintro ⟨u, hu, he⟩
    have huc : u = c := hei he
    exact hsc.not_ge (huc ▸ hu.2)
  have hxR : D.raw.param c ∉ R := by
    rintro ⟨u, hu, he⟩
    have huc : u = c := hei he
    exact hct.not_ge (hu.1.trans_eq huc)
  let O := (U₁ ∩ U₂) ∩ ((T₁ᶜ ∩ T₂ᶜ) ∩ (Lᶜ ∩ Rᶜ))
  have hO : IsOpen O := (hU₁.inter hU₂).inter
    ((hT₁.isOpen_compl.inter hT₂.isOpen_compl).inter (hL.isOpen_compl.inter hR.isOpen_compl))
  have hxO : G ⟨0, by simp⟩ ∈ O := by
    rw [hG0]
    exact ⟨⟨hx₁, hx₂⟩, ⟨⟨hxT₁, hxT₂⟩, hxL, hxR⟩⟩
  have he : (0 : ℝ) < min (e₁ : ℝ) (e₂ : ℝ) := lt_min he₁ he₂
  obtain ⟨r, hr, hr1, hrmin, hGO⟩ := Scale.exists_in_open G hO hxO he
  have hre₁ : r ≤ (e₁ : ℝ) := hrmin.trans (min_le_left _ _)
  have hre₂ : r ≤ (e₂ : ℝ) := hrmin.trans (min_le_right _ _)
  let S := Scale.disk r hr.le hr1
  let H := G.comp S
  have hHi : Function.Injective H := hGi.comp (Scale.disk_injective hr hr1)
  have hH0 : H ⟨0, by simp⟩ = D.raw.param c := by
    change G (Scale.disk r hr.le hr1 ⟨0, by simp⟩) = _
    rw [Scale.disk_zero, hG0]
  have hHO : ∀ z, H z ∈ O := fun z ↦ hGO (Set.mem_range_self z)
  have hbottom₁ : ∀ z, H z ∈ B₁.map '' RectSeam.bottom ↔ z.1.im = 0 ∧ z.1.re ≤ 0 := by
    intro z
    rw [TrimPair.bottom_image D hsc B₁]
    change G (S z) ∈ D.raw.param '' Set.Icc s c ↔ _
    rw [Contact.base_left D.raw.param hei hGR hpref (hHO z).2.2.1]
    change (Scale.disk r hr.le hr1 z).1.im = 0 ∧
      (Scale.disk r hr.le hr1 z).1.re ≤ 0 ↔ _
    rw [Scale.disk_im, Scale.disk_re]
    constructor
    · rintro ⟨hi, hx⟩
      refine ⟨(mul_eq_zero.mp hi).resolve_left hr.ne', ?_⟩
      nlinarith
    · rintro ⟨hi, hx⟩
      exact ⟨by rw [hi, mul_zero], mul_nonpos_of_nonneg_of_nonpos hr.le hx⟩
  have hbottom₂ : ∀ z, H z ∈ B₂.map '' RectSeam.bottom ↔ z.1.im = 0 ∧ 0 ≤ z.1.re := by
    intro z
    rw [TrimPair.bottom_image D hct B₂]
    change G (S z) ∈ D.raw.param '' Set.Icc c t ↔ _
    rw [Contact.base_right D.raw.param hei hGi hG0 hGR hpref (hHO z).2.2.2]
    change (Scale.disk r hr.le hr1 z).1.im = 0 ∧
      0 ≤ (Scale.disk r hr.le hr1 z).1.re ↔ _
    rw [Scale.disk_im, Scale.disk_re]
    constructor
    · rintro ⟨hi, hx⟩
      refine ⟨(mul_eq_zero.mp hi).resolve_left hr.ne', ?_⟩
      nlinarith
    · rintro ⟨hi, hx⟩
      exact ⟨by rw [hi, mul_zero], mul_nonneg hr.le hx⟩
  have hnormal₁ : ∀ z, H z ∈ Set.range g₁ ↔ z.1.re = 0 ∧ 0 ≤ z.1.im := by
    intro z
    exact (Contact.normal_prefix hn₁ (hHO z).2.1.1).trans
      (Contact.scaled_axis G hGi hr hr1 hre₁ z)
  have hnormal₂ : ∀ z, H z ∈ Set.range g₂ ↔ z.1.re = 0 ∧ 0 ≤ z.1.im := by
    intro z
    exact (Contact.normal_prefix hn₂ (hHO z).2.1.2).trans
      (Contact.scaled_axis G hGi hr hr1 hre₂ z)
  have hfront₁ : ∀ z, ‖z.1‖ < pmR →
      (H z ∈ frontier (Set.range B₁.map) ↔ CornerSeam.negativeL z) := by
    intro z _
    rw [hf₁ (H z) (hHO z).1.1]
    simp only [Set.mem_union]
    rw [hbottom₁ z, hnormal₁ z]
    rfl
  have hfront₂ : ∀ z, ‖z.1‖ < pmR →
      (H z ∈ frontier (Set.range B₂.map) ↔ CornerSeam.positiveL z) := by
    intro z _
    rw [hf₂ (H z) (hHO z).1.2]
    simp only [Set.mem_union]
    rw [hbottom₂ z, hnormal₂ z]
    rfl
  have hHR : ∀ z, z.1.im = 0 → H z ∈ D.raw.carrier := by
    intro z hz
    apply (hGR (S z)).mpr
    change (Scale.disk r hr.le hr1 z).1.im = 0
    rw [Scale.disk_im, hz, mul_zero]
  let k := AxisNormal.curve H true
  have hki : Function.Injective k := hHi.comp (AxisNormal.disk_injective true)
  have hk0 : k 0 = g₁ 0 := by
    change H (AxisNormal.disk true 0) = g₁ 0
    rw [AxisNormal.disk_zero, hH0, h0₁]
  have hkg : Set.range k ⊆ Set.range g₁ ∩ Set.range g₂ := by
    rintro y ⟨u, rfl⟩
    have hx : (AxisNormal.disk true u).1.re = 0 := by simp [AxisNormal.disk, AxisNormal.positiveDisk]
    have hy : 0 ≤ (AxisNormal.disk true u).1.im := by
      simpa [AxisNormal.disk, AxisNormal.positiveDisk] using u.2.1
    exact ⟨(hnormal₁ _).mpr ⟨hx, hy⟩, (hnormal₂ _).mpr ⟨hx, hy⟩⟩
  have hray : H '' {z : GenusTwo.Disk | ‖z.1‖ < pmR ∧ z.1.re = 0 ∧ 0 ≤ z.1.im} ⊆
      Set.range g₁ := by
    rintro y ⟨z, hz, rfl⟩
    exact (hnormal₁ z).mpr hz.2
  exact ⟨CornerAssembly.matching D hJ B₁ B₂ k hki hk0 hkg H hHi hH0
    hHR hfront₁ hfront₂ hray⟩

end Topo.MarkedSphere.ArcSurgerySideTaskMatching.Corner
