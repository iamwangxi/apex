import Topo.PLBigonSurgeryPacMan

/-!
# Normalizing the signs of a corner chart

Precomposing a corner chart `F` with the coordinate reflection `(x, y) ↦ (s x, t y)` (signs
`s, t = ±1`) turns the bigon disk into the closed first quadrant, so that
`exists_threeQuarterDisk` applies at every corner of the bigon.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The coordinate reflection `(x, y) ↦ (s x, t y)` as a complex number. -/
def reflC (s t : ℝ) (z : ℂ) : ℂ :=
  ((s * z.re : ℝ) : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I

theorem reflC_re (s t : ℝ) (z : ℂ) : (reflC s t z).re = s * z.re := by simp [reflC]

theorem reflC_im (s t : ℝ) (z : ℂ) : (reflC s t z).im = t * z.im := by simp [reflC]

theorem reflC_norm {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (z : ℂ) :
    ‖reflC s t z‖ = ‖z‖ := by
  have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  have hsq : ‖reflC s t z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      reflC_re, reflC_im]
    nlinarith [h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem reflC_continuous (s t : ℝ) : Continuous (reflC s t) := by
  unfold reflC
  exact (Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_re)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im)).mul
      continuous_const)

theorem reflC_reflC {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (z : ℂ) :
    reflC s t (reflC s t z) = z := by
  have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  apply Complex.ext
  · rw [reflC_re, reflC_re, ← mul_assoc, h1, one_mul]
  · rw [reflC_im, reflC_im, ← mul_assoc, h2, one_mul]

/-- The reflection as a self-map of the closed unit disk. -/
def reflDisk (s t : ℝ) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun w ↦ dpt (reflC s t w.1) (by
      rw [reflC_norm hs ht]
      simpa only [Metric.mem_closedBall, dist_zero_right] using w.2),
    Continuous.subtype_mk ((reflC_continuous s t).comp continuous_subtype_val) _⟩

theorem reflDisk_val {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (w : GenusTwo.Disk) : (reflDisk s t hs ht w).1 = reflC s t w.1 := rfl

theorem reflDisk_reflDisk {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (w : GenusTwo.Disk) : reflDisk s t hs ht (reflDisk s t hs ht w) = w :=
  Subtype.ext (by
    rw [reflDisk_val, reflDisk_val, reflC_reflC hs ht])

theorem reflDisk_injective {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    Function.Injective (reflDisk s t hs ht) := by
  intro w v h
  have := congrArg (reflDisk s t hs ht) h
  rwa [reflDisk_reflDisk, reflDisk_reflDisk] at this

/-- The corner chart with signs normalized to `(1, 1)`, together with all the facts needed. -/
theorem normalize_corner (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (hend : F ⟨0, by simp⟩ = W.left 0 ∨ F ⟨0, by simp⟩ = W.left 1) :
    ∃ F' : C(GenusTwo.Disk, Space), Function.Injective F' ∧ Set.range F' = Set.range F ∧
      F' ⟨0, by simp⟩ = F ⟨0, by simp⟩ ∧
      (∀ z, F' z ∈ a.1 ↔ z.1.im = 0) ∧ (∀ z, F' z ∈ b.1 ↔ z.1.re = 0) ∧
      ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
        (F' z ∈ W.carrier ↔ 0 ≤ z.1.re ∧ 0 ≤ z.1.im) ∧
        (F' z ∈ Set.range W.left ↔ z.1.im = 0 ∧ 0 ≤ z.1.re) ∧
        (F' z ∈ Set.range W.right ↔ z.1.re = 0 ∧ 0 ≤ z.1.im) := by
  obtain ⟨s, t, hs, ht, hstruct⟩ := corner_structure hJ hab W hFi hFa hFb hend
  have h1 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h2 : t * t = 1 := by rcases ht with rfl | rfl <;> norm_num
  let ρ := reflDisk s t hs ht
  refine ⟨F.comp ρ, hFi.comp (reflDisk_injective hs ht), ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨ρ z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨ρ z, by simp [ρ, reflDisk_reflDisk]⟩
  · change F (ρ ⟨0, by simp⟩) = F ⟨0, by simp⟩
    congr 1
    apply Subtype.ext
    change reflC s t 0 = 0
    apply Complex.ext <;> simp [reflC_re, reflC_im]
  · intro z
    change F (ρ z) ∈ a.1 ↔ _
    rw [hFa, reflDisk_val, reflC_im]
    constructor
    · intro h
      rcases hs' : ht with h3 | h3
      · rw [h3] at h; simpa using h
      · rw [h3] at h; simpa using h
    · intro h
      rw [h]
      simp
  · intro z
    change F (ρ z) ∈ b.1 ↔ _
    rw [hFb, reflDisk_val, reflC_re]
    constructor
    · intro h
      rcases hs with h3 | h3
      · rw [h3] at h; simpa using h
      · rw [h3] at h; simpa using h
    · intro h
      rw [h]
      simp
  · intro z hz
    have hρz : ‖(ρ z).1‖ < 1 := by
      rw [reflDisk_val, reflC_norm hs ht]
      exact hz
    obtain ⟨hW, hL, hR⟩ := hstruct (ρ z) hρz
    rw [reflDisk_val, reflC_re, reflC_im] at hW hL hR
    refine ⟨?_, ?_, ?_⟩
    · change F (ρ z) ∈ W.carrier ↔ _
      rw [hW]
      constructor
      · rintro ⟨h3, h4⟩
        exact ⟨by nlinarith [h1], by nlinarith [h2]⟩
      · rintro ⟨h3, h4⟩
        exact ⟨by nlinarith [h1], by nlinarith [h2]⟩
    · change F (ρ z) ∈ Set.range W.left ↔ _
      rw [hL]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨?_, by nlinarith [h1]⟩
        rcases ht with h5 | h5 <;> rw [h5] at h3 <;> simpa using h3
      · rintro ⟨h3, h4⟩
        refine ⟨by rw [h3]; simp, by nlinarith [h1]⟩
    · change F (ρ z) ∈ Set.range W.right ↔ _
      rw [hR]
      constructor
      · rintro ⟨h3, h4⟩
        refine ⟨?_, by nlinarith [h2]⟩
        rcases hs with h5 | h5 <;> rw [h5] at h3 <;> simpa using h3
      · rintro ⟨h3, h4⟩
        refine ⟨by rw [h3]; simp, by nlinarith [h2]⟩

/-- The three-quarter disk at a corner of the bigon, for any round corner chart at `p` or `q`. -/
theorem corner_threeQuarterDisk (hJ : JordanSchoenflies) {a b : Arc}
    (hab : FiniteCrossings a b) (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0)
    (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (hend : F ⟨0, by simp⟩ = W.left 0 ∨ F ⟨0, by simp⟩ = W.left 1) :
    ∃ F' : C(GenusTwo.Disk, Space), Function.Injective F' ∧ Set.range F' = Set.range F ∧
      F' ⟨0, by simp⟩ = F ⟨0, by simp⟩ ∧
      (∀ z, F' z ∈ a.1 ↔ z.1.im = 0) ∧ (∀ z, F' z ∈ b.1 ↔ z.1.re = 0) ∧
      (∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
        (F' z ∈ W.carrier ↔ 0 ≤ z.1.re ∧ 0 ≤ z.1.im) ∧
        (F' z ∈ Set.range W.left ↔ z.1.im = 0 ∧ 0 ≤ z.1.re) ∧
        (F' z ∈ Set.range W.right ↔ z.1.re = 0 ∧ 0 ≤ z.1.im)) ∧
      Nonempty (DiskPatch (closure (F' '' pacRegion))) ∧
      interior (closure (F' '' pacRegion)) = F' '' pacRegion ∧
      frontier (closure (F' '' pacRegion)) =
        Set.range (cornerArc F') ∪ Set.range (outerArc F') ∧
      closure (F' '' pacRegion) ∩ W.carrier = Set.range (cornerArc F') ∧
      Function.Injective (cornerArc F') ∧ Function.Injective (outerArc F') ∧
      cornerArc F' 0 = outerArc F' 0 ∧ cornerArc F' 1 = outerArc F' 1 ∧
      Set.range (cornerArc F') ∩ Set.range (outerArc F') = {cornerArc F' 0, cornerArc F' 1} := by
  obtain ⟨F', hi, hr, h0, hFa', hFb', hstruct⟩ := normalize_corner hJ hab W hFi hFa hFb hend
  have hW : ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 → (F' z ∈ W.carrier ↔ 0 ≤ z.1.re ∧ 0 ≤ z.1.im) :=
    fun z hz ↦ (hstruct z hz).1
  exact ⟨F', hi, hr, h0, hFa', hFb', hstruct, exists_threeQuarterDisk hJ W hi hW⟩

end Topo.PLBigonSurgery
