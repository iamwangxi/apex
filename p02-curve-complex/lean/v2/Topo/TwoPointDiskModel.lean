import Topo.DiskPatchCoordinates

/-!
# A concrete half twist on the standard disk

The rotation is pi on the radius-1/2 subdisk and tapers linearly to zero
at the boundary.  In particular this is a once half twist, rather than
an arbitrary odd permutation of two points.  All statements here are proved.
-/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open DiskArc.Geometry

abbrev Disk := ClosedDisk
def diskInside : Set Disk := {z | ‖z.1‖ < 1}
def diskBoundary : Set Disk := {z | ‖z.1‖ = 1}

def standardParam (s : unitInterval) : Disk :=
  ⟨((s : ℝ) - 1 / 2 : ℝ), by
    change dist (((s : ℝ) - 1 / 2 : ℝ) : ℂ) 0 ≤ 1
    rw [dist_zero_right]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [s.2.1, s.2.2]⟩

def standardArc : Set Disk := Set.range standardParam
def leftPoint : Disk := standardParam 0
def rightPoint : Disk := standardParam 1
def standardPair : Set Disk := {leftPoint, rightPoint}
def fixedSet : Set Disk := diskBoundary ∪ standardPair

theorem standardParam_continuous : Continuous standardParam := by
  apply Continuous.subtype_mk
  fun_prop

theorem standardParam_injective : Function.Injective standardParam := by
  intro s t h
  have he := congrArg (fun z : Disk ↦ z.1.re) h
  apply Subtype.ext
  change (s : ℝ) - 1 / 2 = (t : ℝ) - 1 / 2 at he
  linarith

theorem standardParam_norm (s : unitInterval) : ‖(standardParam s).1‖ ≤ 1 / 2 := by
  change ‖(((s : ℝ) - 1 / 2 : ℝ) : ℂ)‖ ≤ 1 / 2
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

theorem standardArc_inside : standardArc ⊆ diskInside := by
  rintro _ ⟨s, rfl⟩
  exact lt_of_le_of_lt (standardParam_norm s) (by norm_num)

theorem leftPoint_ne_rightPoint : leftPoint ≠ rightPoint := by
  intro he
  have h := standardParam_injective he
  exact zero_ne_one (congrArg Subtype.val h)

def angle (r : ℝ) : ℝ := Real.pi * min 1 (2 * (1 - r))
def phase (r : ℝ) : Circle := Circle.exp (angle r)

theorem phase_continuous : Continuous phase := by
  exact Circle.exp.continuous.comp (by unfold angle; fun_prop)

theorem phase_small {r : ℝ} (hr : r ≤ 1 / 2) : (phase r : ℂ) = -1 := by
  have hm : min (1 : ℝ) (2 * (1 - r)) = 1 := min_eq_left (by linarith)
  simp [phase, angle, hm, Complex.exp_pi_mul_I]

@[simp] theorem phase_one : phase 1 = 1 := by
  simp [phase, angle]

def halfTwist : Disk ≃ₜ Disk where
  toFun z := ⟨(phase ‖z.1‖ : ℂ) * z.1, by
    change dist ((phase ‖z.1‖ : ℂ) * z.1) 0 ≤ 1
    rw [dist_zero_right]
    simpa only [norm_mul, Circle.norm_coe, one_mul] using
      (show ‖z.1‖ ≤ 1 by simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using z.2)⟩
  invFun z := ⟨((phase ‖z.1‖)⁻¹ : Circle) * z.1, by
    change dist (((phase ‖z.1‖)⁻¹ : Circle) * z.1) 0 ≤ 1
    rw [dist_zero_right]
    simpa only [norm_mul, Circle.norm_coe, one_mul] using
      (show ‖z.1‖ ≤ 1 by simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using z.2)⟩
  left_inv z := by
    apply Subtype.ext
    simp only [norm_mul, Circle.norm_coe, one_mul, Circle.coe_inv]
    rw [← mul_assoc, inv_mul_cancel₀ (phase _).coe_ne_zero, one_mul]
  right_inv z := by
    apply Subtype.ext
    simp only [norm_mul, Circle.norm_coe, Circle.coe_inv, norm_inv, inv_one, one_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (phase _).coe_ne_zero, one_mul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp
      (phase_continuous.comp continuous_subtype_val.norm)).mul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp
      (phase_continuous.comp continuous_subtype_val.norm).inv).mul continuous_subtype_val

theorem halfTwist_boundary (z : Disk) (hz : z ∈ diskBoundary) : halfTwist z = z := by
  apply Subtype.ext
  change (phase ‖z.1‖ : ℂ) * z.1 = z.1
  rw [show ‖z.1‖ = 1 from hz, phase_one]
  simp

theorem halfTwist_standardParam (s : unitInterval) :
    halfTwist (standardParam s) = standardParam (unitInterval.symm s) := by
  apply Subtype.ext
  change (phase ‖(standardParam s).1‖ : ℂ) * (((s : ℝ) - 1 / 2 : ℝ) : ℂ) =
    (((unitInterval.symm s : ℝ) - 1 / 2 : ℝ) : ℂ)
  rw [phase_small (standardParam_norm s), unitInterval.coe_symm_eq]
  push_cast
  ring

theorem halfTwist_left : halfTwist leftPoint = rightPoint := by
  simpa [leftPoint, rightPoint] using halfTwist_standardParam 0

theorem halfTwist_right : halfTwist rightPoint = leftPoint := by
  simpa [leftPoint, rightPoint] using halfTwist_standardParam 1

theorem halfTwist_standardArc : halfTwist '' standardArc = standardArc := by
  ext z
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨unitInterval.symm s, (halfTwist_standardParam s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨standardParam (unitInterval.symm s), ⟨_, rfl⟩, ?_⟩
    simp [halfTwist_standardParam]

theorem homeomorph_inv_image {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ X) {S : Set X} (hh : h '' S = S) : (h⁻¹ : X ≃ₜ X) '' S = S := by
  calc
    (h⁻¹ : X ≃ₜ X) '' S = (h⁻¹ : X ≃ₜ X) '' (h '' S) := congrArg _ hh.symm
    _ = S := by rw [Set.image_image]; simp

theorem homeomorph_pow_image {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ X) {S : Set X} (hh : h '' S = S) (n : ℕ) : (h ^ n) '' S = S := by
  induction n with
  | zero =>
    change id '' S = S
    exact Set.image_id S
  | succ n ih =>
    rw [pow_succ']
    change (fun x ↦ h ((h ^ n) x)) '' S = S
    rw [← Set.image_image, ih, hh]

theorem homeomorph_zpow_image {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ X) {S : Set X} (hh : h '' S = S) (n : ℤ) : (h ^ n) '' S = S := by
  cases n with
  | ofNat n => simpa using homeomorph_pow_image h hh n
  | negSucc n =>
    rw [zpow_negSucc]
    exact homeomorph_inv_image _ (homeomorph_pow_image h hh (n + 1))

theorem halfTwist_zpow_standardArc (n : ℤ) : (halfTwist ^ n) '' standardArc = standardArc :=
  homeomorph_zpow_image halfTwist halfTwist_standardArc n

end Topo.TwoPointDiskTwist
