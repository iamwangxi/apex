import Topo.ArcSurgeryTaskSideQuarter

/-! Orientation of the two physical raw branches in a crossing chart.
The elementary interval argument allows an old loop without identifying
its two endpoint parameters. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Axes
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery
open Quarter

def fullRealAxis : C(unitInterval, GenusTwo.Disk) := swapDisk.comp HalfWindow.fullAxisDisk

@[simp] theorem fullRealAxis_re (s : unitInterval) : (fullRealAxis s).1.re = 2 * (s : ℝ) - 1 := by
  change (swapDisk (HalfWindow.fullAxisDisk s)).1.re = _
  rw [swapDisk_re, HalfWindow.fullAxisDisk_im]

@[simp] theorem fullRealAxis_im (s : unitInterval) : (fullRealAxis s).1.im = 0 := by
  change (swapDisk (HalfWindow.fullAxisDisk s)).1.im = _
  rw [swapDisk_im, HalfWindow.fullAxisDisk_re]

@[simp] theorem fullRealAxis_mid : fullRealAxis mid = ⟨0, by simp⟩ := by
  apply Subtype.ext
  apply Complex.ext <;> simp [mid]

theorem fullRealAxis_injective : Function.Injective fullRealAxis :=
  swapDisk_injective.comp HalfWindow.fullAxisDisk_injective

/-- The part of an actual embedded interval before its center is exactly
one of the two horizontal half axes of the chart. -/
theorem horizontal_prefix_side (e : C(unitInterval, Space)) (hei : Function.Injective e)
    (τ : unitInterval) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = e τ)
    (hFe : ∀ z, F z ∈ Set.range e ↔ z.1.im = 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z : GenusTwo.Disk, z.1.im = 0 →
      (F z ∈ e '' Set.Icc (0 : unitInterval) τ ↔ 0 ≤ z.1.re * s) := by
  let ℓ := F.comp fullRealAxis
  have hemb : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding hei).isEmbedding
  have hsub : Set.range ℓ ⊆ Set.range e := by
    rintro x ⟨t, rfl⟩
    exact (hFe _).mpr (fullRealAxis_im t)
  let ρ : Set.range e ≃ₜ unitInterval := hemb.toHomeomorph.symm
  let g : unitInterval → unitInterval := fun t ↦ ρ ⟨ℓ t, hsub (Set.mem_range_self t)⟩
  have hgc : Continuous g := ρ.continuous.comp (ℓ.continuous.subtype_mk _)
  have hmap : ∀ t, e (g t) = ℓ t := fun t ↦
    congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply ⟨ℓ t, hsub (Set.mem_range_self t)⟩)
  have hgi : Function.Injective g := by
    intro s t he
    apply hFi.comp fullRealAxis_injective
    exact (hmap s).symm.trans ((congrArg e he).trans (hmap t))
  have hmid : g mid = τ := by
    apply hei
    have he := hmap mid
    change e (g mid) = F (fullRealAxis mid) at he
    rw [fullRealAxis_mid, hF0] at he
    exact he
  have haxis : ∀ z : GenusTwo.Disk, z.1.im = 0 →
      ∃ t : unitInterval, ℓ t = F z ∧ (t : ℝ) = (z.1.re + 1) / 2 := by
    intro z hz
    have hb : |z.1.re| ≤ 1 := (Complex.abs_re_le_norm z.1).trans
      (mem_closedBall_zero_iff.mp z.2)
    let t : unitInterval := ⟨(z.1.re + 1) / 2, by
      constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]⟩
    refine ⟨t, ?_, rfl⟩
    apply congrArg F
    apply Subtype.ext
    apply Complex.ext
    · rw [fullRealAxis_re]
      change 2 * ((z.1.re + 1) / 2) - 1 = z.1.re
      ring
    · exact (fullRealAxis_im t).trans hz.symm
  have hmem : ∀ z t, ℓ t = F z →
      (F z ∈ e '' Set.Icc (0 : unitInterval) τ ↔ g t ≤ τ) := by
    intro z t het
    constructor
    · rintro ⟨u, hu, hux⟩
      have he : u = g t := hei (hux.trans ((hmap t).trans het).symm)
      exact he ▸ hu.2
    · intro ht
      exact ⟨g t, ⟨(g t).2.1, ht⟩, (hmap t).trans het⟩
  rcases hgc.strictMono_of_inj hgi with hm | ha
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro z hz
    obtain ⟨t, het, ht⟩ := haxis z hz
    rw [hmem z t het, ← hmid, hm.le_iff_le]
    change (t : ℝ) ≤ 1 / 2 ↔ 0 ≤ z.1.re * (-1)
    rw [ht]
    constructor <;> intro h <;> linarith
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro z hz
    obtain ⟨t, het, ht⟩ := haxis z hz
    have hle : g t ≤ g mid ↔ mid ≤ t := by
      constructor
      · intro h
        by_contra hn
        exact (ha (not_le.mp hn)).not_ge h
      · intro h
        exact ha.antitone h
    rw [hmem z t het, ← hmid, hle]
    change 1 / 2 ≤ (t : ℝ) ↔ 0 ≤ z.1.re * 1
    rw [ht]
    constructor <;> intro h <;> linarith

def initial (a : ProperArc) (r : unitInterval) : C(unitInterval, Space) :=
  ⟨fun s ↦ a.param (affI 0 r s), a.param.continuous.comp (affI_continuous 0 r)⟩

theorem initial_injective (a : ProperArc) {r : unitInterval} (hr0 : 0 < r) (hr1 : r < 1) :
    Function.Injective (initial a r) := by
  intro s t h
  rcases a.simple _ _ h with he | ⟨_, he⟩ | ⟨he, _⟩
  · exact affI_injective hr0 he
  · exact False.elim (hr1.not_ge (he ▸ (affI_mem_Icc hr0.le t).2))
  · exact False.elim (hr1.not_ge (he ▸ (affI_mem_Icc hr0.le s).2))

theorem initial_range (a : ProperArc) {r : unitInterval} (hr0 : 0 < r) :
    Set.range (initial a r) = a.param '' Set.Icc 0 r := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, rfl⟩
    exact ⟨affI 0 r s, affI_mem_Icc hr0.le s, rfl⟩
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj hr0 hs
    exact ⟨t, by change a.param (affI 0 r t) = a.param s; rw [ht]⟩

theorem initial_prefix_range (a : ProperArc) {r : unitInterval} (hr0 : 0 < r)
    (τ : unitInterval) :
    initial a r '' Set.Icc (0 : unitInterval) τ = a.param '' Set.Icc 0 (affI 0 r τ) := by
  apply Set.Subset.antisymm
  · rintro x ⟨s, hs, rfl⟩
    refine ⟨affI 0 r s, ⟨(affI_mem_Icc hr0.le s).1, ?_⟩, rfl⟩
    change (affI 0 r s : ℝ) ≤ (affI 0 r τ : ℝ)
    rw [affI_val, affI_val]
    have hs' : (s : ℝ) ≤ τ := hs.2
    have hr' : (0 : ℝ) < r := hr0
    simp only [Set.Icc.coe_zero, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right hs' hr'.le
  · rintro x ⟨s, hs, rfl⟩
    obtain ⟨t, ht⟩ := affI_surj hr0 ⟨hs.1, hs.2.trans (affI_mem_Icc hr0.le τ).2⟩
    refine ⟨t, ⟨t.2.1, ?_⟩, by change a.param (affI 0 r t) = a.param s; rw [ht]⟩
    have hs' : (s : ℝ) ≤ affI 0 r τ := hs.2
    have ht' : (affI 0 r t : ℝ) = s := congrArg Subtype.val ht
    have hr' : (0 : ℝ) < r := hr0
    rw [affI_val] at hs' ht'
    simp only [Set.Icc.coe_zero, mul_zero, zero_add] at hs' ht'
    change (t : ℝ) ≤ τ
    nlinarith

end Topo.MarkedSphere.ArcSurgeryTaskSide.Axes
