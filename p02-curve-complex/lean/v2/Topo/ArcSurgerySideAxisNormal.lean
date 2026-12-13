import Topo.ArcSurgerySideSharedBoundary

/-! Supported matching to an explicit full transverse axis yields an
exact straight initial normal prefix in the physical raw chart. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.AxisNormal
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

def positiveDisk : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun t ↦ ⟨((t : ℝ) : ℂ) * Complex.I, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_of_nonneg t.2.1]
    exact t.2.2⟩, by apply Continuous.subtype_mk; fun_prop⟩

def disk (b : Bool) : C(unitInterval, GenusTwo.Disk) :=
  if b then positiveDisk else (reflDisk 1 (-1) (Or.inl rfl) (Or.inr rfl)).comp positiveDisk

theorem disk_norm (b : Bool) (t : unitInterval) : ‖(disk b t).1‖ = (t : ℝ) := by
  cases b
  · change ‖reflC 1 (-1) (((t : ℝ) : ℂ) * Complex.I)‖ = _
    rw [reflC_norm (Or.inl rfl) (Or.inr rfl)]
    simp [abs_of_nonneg t.2.1]
  · change ‖((t : ℝ) : ℂ) * Complex.I‖ = _
    simp [abs_of_nonneg t.2.1]

theorem disk_height (b : Bool) (t : unitInterval) : HalfWindow.height b (disk b t).1 = (t : ℝ) := by
  cases b <;> simp [disk, positiveDisk, HalfWindow.height, reflDisk_val, reflC_im]

theorem disk_zero (b : Bool) : disk b 0 = ⟨0, by simp⟩ := by
  apply Subtype.ext
  cases b <;> simp [disk, positiveDisk, reflDisk_val, reflC]

theorem disk_injective (b : Bool) : Function.Injective (disk b) := by
  intro u v he
  have hh := congrArg (fun z : GenusTwo.Disk ↦ HalfWindow.height b z.1) he
  rw [disk_height, disk_height] at hh
  exact Subtype.ext hh

def curve (F : C(GenusTwo.Disk, Space)) (b : Bool) : C(unitInterval, Space) := F.comp (disk b)

theorem straighten (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hJ : JordanSchoenflies) {R A : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F) (b : Bool)
    (P : DiskPatch (HalfWindow.chartHalfDisk F b))
    (hm : Disjoint (HalfWindow.chartHalfDisk F b) marks)
    (hR : Disjoint R (interior (HalfWindow.chartHalfDisk F b)))
    (hOld : Disjoint A (interior (HalfWindow.chartHalfDisk F b)))
    (g : C(unitInterval, Space)) (hg : Function.Injective g)
    (h0 : F ⟨0, by simp⟩ = g 0) (h1 : g 1 ∉ HalfWindow.chartHalfDisk F b)
    (hentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      g t ∈ interior (HalfWindow.chartHalfDisk F b)) :
    ∃ H : AmbientIsotopy marks, (∀ t x, x ∈ R ∪ A → H.slice t x = x) ∧
      ∃ d e : unitInterval, 0 < d ∧ 0 < e ∧
        (H.slice 1 '' (g '' Set.Icc (0 : unitInterval) d)) =
          curve F b '' Set.Icc (0 : unitInterval) e := by
  let f := curve F b
  have hf : Function.Injective f := hFi.comp (disk_injective b)
  have hf0 : f 0 = g 0 := by
    change F (disk b 0) = g 0
    rw [disk_zero, h0]
  have hf1 : f 1 ∉ HalfWindow.chartHalfDisk F b := by
    intro hh
    rw [HalfWindow.chartHalfDisk_carrier] at hh
    obtain ⟨z, hz, he⟩ := hh
    have heq : z = disk b 1 := hFi he
    have hn := hz.1
    rw [heq, disk_norm] at hn
    norm_num at hn
  have hfentry : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε →
      f t ∈ interior (HalfWindow.chartHalfDisk F b) := by
    refine ⟨mid, by change (0 : ℝ) < 1 / 2; norm_num, ?_⟩
    intro t ht0 ht
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    exact ⟨disk b t, ⟨by rw [disk_norm]; exact ht, by rw [disk_height]; exact ht0⟩, rfl⟩
  have hg0front : g 0 ∈ frontier (HalfWindow.chartHalfDisk F b) := by
    rw [← h0]
    exact HalfWindow.chartHalfDisk_center_frontier hJ hFi b
  obtain ⟨τ₁, τ₂, _, _, k, H, hk, hk0, _, _, hbdry, hfix, hmeet, _⟩ :=
    NormalMatch.align hS hA P hm hR hOld g f hg hf hf0.symm hg0front h1 hf1 hentry hfentry
  let g' := (Transport.motion (H.slice 1)).comp g
  have hg' : Function.Injective g' := (H.slice 1).injective.comp hg
  have hk0' : k 0 = g' 0 := by
    exact hk0.trans (hbdry 1 (g 0) hg0front).symm
  have hkg : Set.range k ⊆ Set.range g' ∩ Set.range f := by
    intro y hy
    have hh := hmeet.symm ▸ hy
    obtain ⟨z, ⟨u, _, hu⟩, hzy⟩ := hh.1
    obtain ⟨v, _, hv⟩ := hh.2
    exact ⟨⟨u, (congrArg (H.slice 1) hu).trans hzy⟩, ⟨v, hv⟩⟩
  obtain ⟨γ, d, e, _, _, hd, _, he, _, hγd, hγe⟩ :=
    PrefixCrop.short_common_prefix g' f k hg' hf hk hk0' (hk0.trans hf0.symm) hkg
      (by norm_num : (0 : unitInterval) < 1) (by norm_num : (0 : unitInterval) < 1)
  refine ⟨H, hfix, d, e, hd, he, ?_⟩
  rw [← Set.image_comp]
  exact hγd.symm.trans hγe

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- The current ordinary right normal can be made exactly transverse for a
positive initial interval, while preserving the entire actual prefix band. -/
theorem ordinary_right (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    {s c : unitInterval} (B : PositiveBands.Data D s c)
    (hc0 : 0 < c) (hc1 : c < 1) (hcut : D.raw.param c ≠ w.param D.time) :
    ∃ F : C(GenusTwo.Disk, Space), ∃ b : Bool,
      Function.Injective F ∧ F ⟨0, by simp⟩ = D.raw.param c ∧
      (∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0) ∧
      ∃ B' : PositiveBands.Data D s c, ∃ H : AmbientIsotopy marks,
        B'.map = (Transport.motion (H.slice 1)).comp B.map ∧
        (∀ u x, x ∈ D.raw.carrier ∪ a.toArc.interior → H.slice u x = x) ∧
        ∃ d e : unitInterval, 0 < d ∧ 0 < e ∧
          RectSeam.fiber B'.map 1 '' Set.Icc (0 : unitInterval) d =
            curve F b '' Set.Icc (0 : unitInterval) e := by
  obtain ⟨F, b, hFi, hF0, hFR, _, P, hm, hR, hOld, _, hout, hentry⟩ :=
    OrdinaryWindow.right_normal_window D ht hJ B hc0 hc1 hcut
  have hg0 : RectSeam.fiber B.map 1 0 = D.raw.param c := by
    change B.map (1, 0) = _
    rw [B.base, affI_one]
  obtain ⟨H, hfix, d, e, hd, he, hstraight⟩ :=
    straighten hS hA hJ F hFi b P hm hR hOld (RectSeam.fiber B.map 1)
      (PositiveBands.normal_injective D B 1) (hF0.trans hg0.symm) hout hentry
  let B' := Transport.band D B (H.slice 1) (hfix 1)
  refine ⟨F, b, hFi, hF0, hFR, B', H, rfl, hfix, d, e, hd, he, ?_⟩
  rw [← Set.image_comp] at hstraight
  exact hstraight

end Topo.MarkedSphere.ArcSurgeryTaskSide.AxisNormal
