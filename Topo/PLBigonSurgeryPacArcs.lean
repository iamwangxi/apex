import Topo.PLBigonSurgeryRegion

/-!
# Two explicit arcs bounding the three-quarter disk

In the complex plane, with radius `pmR = 1/2`: the corner arc from `pmR` through `0` to `pmR * i`,
and the outer arc, the three-quarter circle from `pmR * i` around to `pmR`.  They are embedded,
meet exactly in their endpoints, and cover exactly the boundary points of the closed three-quarter
disk.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery

def pmR : ℝ := 1 / 2

theorem pmR_pos : 0 < pmR := by norm_num [pmR]

theorem pmR_lt_one : pmR < 1 := by norm_num [pmR]

/-- The corner arc: `pmR` to `0` to `pmR * i`. -/
def cornerC (τ : unitInterval) : ℂ :=
  ((pmR * max 0 (1 - 2 * (τ : ℝ)) : ℝ) : ℂ) +
    ((pmR * max 0 (2 * (τ : ℝ) - 1) : ℝ) : ℂ) * Complex.I

/-- The outer arc: `pmR * i` around the three-quarter circle to `pmR`, traversed from `pmR`. -/
def outerC (τ : unitInterval) : ℂ :=
  (pmR : ℂ) * ((Circle.exp (2 * π - 3 * π / 2 * (τ : ℝ)) : Circle) : ℂ)

theorem cornerC_re (τ : unitInterval) : (cornerC τ).re = pmR * max 0 (1 - 2 * (τ : ℝ)) := by
  simp [cornerC]

theorem cornerC_im (τ : unitInterval) : (cornerC τ).im = pmR * max 0 (2 * (τ : ℝ) - 1) := by
  simp [cornerC]

theorem cornerC_continuous : Continuous cornerC := by
  unfold cornerC
  have h1 : Continuous fun τ : unitInterval ↦ max 0 (1 - 2 * (τ : ℝ)) :=
    continuous_const.max (by fun_prop)
  have h2 : Continuous fun τ : unitInterval ↦ max 0 (2 * (τ : ℝ) - 1) :=
    continuous_const.max (by fun_prop)
  exact (Complex.continuous_ofReal.comp (continuous_const.mul h1)).add
    ((Complex.continuous_ofReal.comp (continuous_const.mul h2)).mul continuous_const)

theorem outerC_continuous : Continuous outerC := by
  unfold outerC
  have : Continuous fun τ : unitInterval ↦ ((Circle.exp (2 * π - 3 * π / 2 * (τ : ℝ)) : Circle) : ℂ) :=
    continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))
  exact continuous_const.mul this

theorem cornerC_of_le {τ : unitInterval} (h : (τ : ℝ) ≤ 1 / 2) :
    cornerC τ = ((pmR * (1 - 2 * (τ : ℝ)) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [cornerC_re, max_eq_right (by linarith)]
    simp
  · rw [cornerC_im, max_eq_left (by linarith)]
    simp

theorem cornerC_of_ge {τ : unitInterval} (h : 1 / 2 ≤ (τ : ℝ)) :
    cornerC τ = ((pmR * (2 * (τ : ℝ) - 1) : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · rw [cornerC_re, max_eq_left (by linarith)]
    simp
  · rw [cornerC_im, max_eq_right (by linarith)]
    simp

theorem cornerC_norm_le (τ : unitInterval) : ‖cornerC τ‖ ≤ pmR := by
  have h0 := τ.2.1
  have h1 := τ.2.2
  rcases le_total (τ : ℝ) (1 / 2) with h | h
  · rw [cornerC_of_le h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := pmR_pos; nlinarith)]
    have := pmR_pos
    nlinarith
  · rw [cornerC_of_ge h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := pmR_pos; nlinarith)]
    have := pmR_pos
    nlinarith

theorem cornerC_norm_eq_iff (τ : unitInterval) :
    ‖cornerC τ‖ = pmR ↔ τ = 0 ∨ τ = 1 := by
  have h0 := τ.2.1
  have h1 := τ.2.2
  have hp := pmR_pos
  rcases le_total (τ : ℝ) (1 / 2) with h | h
  · rw [cornerC_of_le h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith)]
    constructor
    · intro he
      left
      apply Subtype.ext
      change (τ : ℝ) = 0
      nlinarith
    · rintro (he | he)
      · rw [he]
        simp
      · have := congrArg Subtype.val he
        change (τ : ℝ) = 1 at this
        linarith
  · rw [cornerC_of_ge h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith)]
    constructor
    · intro he
      right
      apply Subtype.ext
      change (τ : ℝ) = 1
      nlinarith
    · rintro (he | he)
      · have := congrArg Subtype.val he
        change (τ : ℝ) = 0 at this
        linarith
      · rw [he]
        norm_num

theorem outerC_norm (τ : unitInterval) : ‖outerC τ‖ = pmR := by
  unfold outerC
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pmR_pos]

theorem cornerC_injective : Function.Injective cornerC := by
  intro τ σ h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [cornerC_re, cornerC_re] at hre
  rw [cornerC_im, cornerC_im] at him
  have hp := pmR_pos
  have hre' : max 0 (1 - 2 * (τ : ℝ)) = max 0 (1 - 2 * (σ : ℝ)) :=
    mul_left_cancel₀ hp.ne' hre
  have him' : max 0 (2 * (τ : ℝ) - 1) = max 0 (2 * (σ : ℝ) - 1) :=
    mul_left_cancel₀ hp.ne' him
  have hid : ∀ a : ℝ, max 0 (1 - 2 * a) - max 0 (2 * a - 1) = 1 - 2 * a := by
    intro a
    rcases le_total a (1 / 2) with ha | ha
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  have h1 := hid (τ : ℝ)
  have h2 := hid (σ : ℝ)
  apply Subtype.ext
  change (τ : ℝ) = σ
  linarith

theorem outerC_injective : Function.Injective outerC := by
  intro τ σ h
  have hp := pmR_pos
  have h0 : (pmR : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h' := mul_left_cancel₀ h0 h
  have h'' := Circle.ext h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h''
  have hτ0 := τ.2.1
  have hτ1 := τ.2.2
  have hσ0 := σ.2.1
  have hσ1 := σ.2.2
  have hπ := Real.pi_pos
  have hlt : (m : ℝ) < 1 := by nlinarith
  have hgt : (-1 : ℝ) < m := by nlinarith
  have hm0 : m = 0 := by
    have h1 : m < 1 := by exact_mod_cast hlt
    have h2 : -1 < m := by exact_mod_cast hgt
    omega
  rw [hm0] at hm
  apply Subtype.ext
  change (τ : ℝ) = σ
  push_cast at hm
  nlinarith

theorem cornerC_zero : cornerC 0 = (pmR : ℂ) := by
  rw [cornerC_of_le (by simp)]
  simp

theorem cornerC_one : cornerC 1 = (pmR : ℂ) * Complex.I := by
  rw [cornerC_of_ge (by norm_num)]
  norm_num

theorem outerC_zero : outerC 0 = (pmR : ℂ) := by
  unfold outerC
  simp [Circle.exp_two_pi]

theorem outerC_one : outerC 1 = (pmR : ℂ) * Complex.I := by
  unfold outerC
  have : (2 * π - 3 * π / 2 * ((1 : unitInterval) : ℝ)) = π / 2 := by
    simp
    ring
  rw [this, Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

theorem corner_outer_meet {τ σ : unitInterval} (h : cornerC τ = outerC σ) :
    (τ = 0 ∧ σ = 0) ∨ (τ = 1 ∧ σ = 1) := by
  have hn : ‖cornerC τ‖ = pmR := by rw [h, outerC_norm]
  rcases (cornerC_norm_eq_iff τ).mp hn with rfl | rfl
  · left
    refine ⟨rfl, outerC_injective ?_⟩
    rw [← h, cornerC_zero, outerC_zero]
  · right
    refine ⟨rfl, outerC_injective ?_⟩
    rw [← h, cornerC_one, outerC_one]

theorem cornerC_re_nonneg (τ : unitInterval) : 0 ≤ (cornerC τ).re := by
  rw [cornerC_re]
  exact mul_nonneg pmR_pos.le (le_max_left _ _)

theorem cornerC_im_nonneg (τ : unitInterval) : 0 ≤ (cornerC τ).im := by
  rw [cornerC_im]
  exact mul_nonneg pmR_pos.le (le_max_left _ _)

theorem exists_cornerC {w : ℂ} (hn : ‖w‖ ≤ pmR) (hr : 0 ≤ w.re) (hi : 0 ≤ w.im)
    (h : w.re = 0 ∨ w.im = 0) : ∃ τ, cornerC τ = w := by
  have hp := pmR_pos
  have hre_le : w.re ≤ pmR := (Complex.re_le_norm w).trans hn
  have him_le : w.im ≤ pmR := (Complex.im_le_norm w).trans hn
  rcases h with h | h
  · -- imaginary axis
    have hτ : 0 ≤ (1 + w.im / pmR) / 2 ∧ (1 + w.im / pmR) / 2 ≤ 1 := by
      have h1 : 0 ≤ w.im / pmR := div_nonneg hi hp.le
      have h2 : w.im / pmR ≤ 1 := (div_le_one hp).mpr him_le
      constructor <;> linarith
    refine ⟨⟨(1 + w.im / pmR) / 2, hτ⟩, ?_⟩
    have hge : 1 / 2 ≤ (1 + w.im / pmR) / 2 := by
      have : 0 ≤ w.im / pmR := div_nonneg hi hp.le
      linarith
    rw [cornerC_of_ge (τ := ⟨(1 + w.im / pmR) / 2, hτ⟩) hge]
    apply Complex.ext
    · simp [h]
    · simp
      field_simp
      ring
  · have hτ : 0 ≤ (1 - w.re / pmR) / 2 ∧ (1 - w.re / pmR) / 2 ≤ 1 := by
      have h1 : 0 ≤ w.re / pmR := div_nonneg hr hp.le
      have h2 : w.re / pmR ≤ 1 := (div_le_one hp).mpr hre_le
      constructor <;> linarith
    refine ⟨⟨(1 - w.re / pmR) / 2, hτ⟩, ?_⟩
    have hle : (1 - w.re / pmR) / 2 ≤ 1 / 2 := by
      have : 0 ≤ w.re / pmR := div_nonneg hr hp.le
      linarith
    rw [cornerC_of_le (τ := ⟨(1 - w.re / pmR) / 2, hτ⟩) hle]
    apply Complex.ext
    · simp
      field_simp
      ring
    · simp [h]

theorem exists_outerC {w : ℂ} (hn : ‖w‖ = pmR) (h : ¬(0 < w.re ∧ 0 < w.im)) :
    ∃ σ, outerC σ = w := by
  have hp := pmR_pos
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, π / 2 ≤ θ → θ ≤ 2 * π → Circle.exp θ = Circle.exp w.arg →
      ∃ σ, outerC σ = w := by
    intro θ h1 h2 hθ
    have hσ : 0 ≤ (2 * π - θ) / (3 * π / 2) ∧ (2 * π - θ) / (3 * π / 2) ≤ 1 := by
      constructor
      · apply div_nonneg <;> linarith
      · rw [div_le_one (by positivity)]
        linarith
    refine ⟨⟨(2 * π - θ) / (3 * π / 2), hσ⟩, ?_⟩
    unfold outerC
    have : (2 * π - 3 * π / 2 * (((⟨(2 * π - θ) / (3 * π / 2), hσ⟩ : unitInterval)) : ℝ)) = θ := by
      change 2 * π - 3 * π / 2 * ((2 * π - θ) / (3 * π / 2)) = θ
      field_simp
      ring
    rw [this, hθ, Circle.coe_exp]
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [hn] at this
    exact this
  have ha1 := Complex.neg_pi_lt_arg w
  have ha2 := Complex.arg_le_pi w
  rcases le_or_gt (π / 2) w.arg with hc | hc
  · exact key w.arg hc (by linarith) rfl
  · rcases le_or_gt w.arg 0 with hd | hd
    · refine key (w.arg + 2 * π) (by linarith) (by linarith) ?_
      exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
    · exfalso
      apply h
      have hcos : 0 < Real.cos w.arg := Real.cos_pos_of_mem_Ioo ⟨by linarith, hc⟩
      have hsin : 0 < Real.sin w.arg := Real.sin_pos_of_pos_of_lt_pi hd (by linarith)
      have hnpos : 0 < ‖w‖ := by rw [hn]; exact hp
      refine ⟨?_, ?_⟩
      · rw [← Complex.norm_mul_cos_arg]
        positivity
      · rw [← Complex.norm_mul_sin_arg]
        positivity

end Topo.PLBigonSurgery
