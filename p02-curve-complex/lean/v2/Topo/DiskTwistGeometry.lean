import Topo.DiskTreeGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Explicit radial full twists and their embedded spoke representatives -/

noncomputable section

namespace Topo.DiskArc.Geometry

def profile (r : ℝ) : ℝ := max 0 (min 1 (3 - 4 * r))

@[fun_prop] theorem continuous_profile : Continuous profile := by unfold profile; fun_prop

theorem profile_inner {r : ℝ} (h : r ≤ 1 / 2) : profile r = 1 := by
  unfold profile
  rw [min_eq_left (by linarith)]
  norm_num

theorem profile_outer {r : ℝ} (h : 3 / 4 ≤ r) : profile r = 0 := by
  unfold profile
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

/-- The real family also supplies inverses; integer parameters are full twists.
The intermediate real maps need not fix the two interior marked points. -/
def radialTwist (s : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * s * profile ‖z‖ : ℝ) : ℂ) * Complex.I) * z

theorem continuous_radialTwist (s : ℝ) : Continuous (radialTwist s) := by
  unfold radialTwist
  fun_prop

@[simp] theorem norm_radialTwist (s : ℝ) (z : ℂ) : ‖radialTwist s z‖ = ‖z‖ := by
  unfold radialTwist
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

@[simp] theorem radialTwist_zero (z : ℂ) : radialTwist 0 z = z := by
  simp [radialTwist]

theorem radialTwist_add (s t : ℝ) (z : ℂ) :
    radialTwist (s + t) z = radialTwist s (radialTwist t z) := by
  unfold radialTwist
  rw [show ‖Complex.exp (((2 * Real.pi * t * profile ‖z‖ : ℝ) : ℂ) * Complex.I) * z‖ =
    ‖z‖ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]]
  have he : (((2 * Real.pi * (s + t) * profile ‖z‖ : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * s * profile ‖z‖ : ℝ) : ℂ) * Complex.I) +
      (((2 * Real.pi * t * profile ‖z‖ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_add, mul_assoc]

def twistHomeomorph (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := radialTwist s
  invFun := radialTwist (-s)
  left_inv := by intro z; rw [← radialTwist_add]; simp
  right_inv := by intro z; rw [← radialTwist_add]; simp
  continuous_toFun := continuous_radialTwist s
  continuous_invFun := continuous_radialTwist (-s)

theorem radialTwist_outer (s : ℝ) (z : ℂ) (hz : 3 / 4 ≤ ‖z‖) : radialTwist s z = z := by
  simp [radialTwist, profile_outer hz]

theorem fullTwist_inner (n : ℤ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    radialTwist n z = z := by
  unfold radialTwist
  rw [profile_inner hz, mul_one]
  have he : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, one_mul]

def complexPoint (p : Point) : ℂ := ⟨p.1, p.2⟩

theorem complexPoint_injective : Function.Injective complexPoint := by
  intro p q h
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem continuous_complexPoint : Continuous complexPoint := by
  exact Complex.equivRealProdCLM.symm.continuous

theorem complex_core_norm (t : unitInterval) : ‖complexPoint (baseCore t)‖ ≤ 1 / 2 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  change ‖(⟨-(1 / 4) + (t : ℝ) / 2, 0⟩ : ℂ)‖ ≤ 1 / 2
  rw [show (⟨-(1 / 4) + (t : ℝ) / 2, 0⟩ : ℂ) =
    ((-(1 / 4) + (t : ℝ) / 2 : ℝ) : ℂ) by rfl, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

def twistedSpoke (n : ℤ) (x i : Bool) (t : unitInterval) : ℂ :=
  radialTwist n (complexPoint (baseSpoke x i t))

def fixedCore (t : unitInterval) : ℂ := complexPoint (baseCore t)

theorem twistedSpoke_zero (n : ℤ) (x i : Bool) :
    twistedSpoke n x i 0 = complexPoint (boundaryX x, 0) := by
  unfold twistedSpoke
  rw [baseSpoke_zero]
  apply radialTwist_outer
  cases x <;> norm_num [complexPoint, boundaryX, Complex.norm_def]

theorem twistedSpoke_one (n : ℤ) (x i : Bool) :
    twistedSpoke n x i 1 = complexPoint (interiorX i, 0) := by
  unfold twistedSpoke
  rw [baseSpoke_one]
  apply fullTwist_inner
  cases i <;> norm_num [complexPoint, interiorX, Complex.norm_def]

theorem norm_complexPoint_sq (p : Point) : ‖complexPoint p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, complexPoint, pow_two]

theorem twistedSpoke_in_open_disc (n : ℤ) (x i : Bool) {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) : ‖twistedSpoke n x i t‖ < 1 := by
  unfold twistedSpoke
  rw [norm_radialTwist]
  have h := spoke_in_open_disc x i ht0
  rw [← norm_complexPoint_sq] at h
  nlinarith [norm_nonneg (complexPoint (baseSpoke x i t))]

def twistedSpokePath (n : ℤ) (x i : Bool) :
    Path (complexPoint (boundaryX x, 0)) (complexPoint (interiorX i, 0)) where
  toFun := twistedSpoke n x i
  continuous_toFun := (continuous_radialTwist n).comp
    (continuous_complexPoint.comp (continuous_baseSpoke x i))
  source' := twistedSpoke_zero n x i
  target' := twistedSpoke_one n x i

theorem twistedSpoke_embedding (n : ℤ) (x i : Bool) :
    Topology.IsClosedEmbedding (twistedSpoke n x i) := by
  apply Continuous.isClosedEmbedding
  · exact (continuous_radialTwist n).comp ((continuous_complexPoint).comp
      (continuous_baseSpoke x i))
  · exact (twistHomeomorph (n : ℝ)).injective.comp
      (complexPoint_injective.comp (baseSpoke_injective x i))

/-- Every integer twist has a genuine embedded representative disjoint from
one and the same fixed core curve. No isotopy conclusion is used here. -/
theorem fixedCore_twistedSpoke_disjoint (n : ℤ) (x i : Bool) (s t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) : fixedCore s ≠ twistedSpoke n x i t := by
  have hd := transported_disjoint (fun p ↦ radialTwist n (complexPoint p))
    ((twistHomeomorph (n : ℝ)).injective.comp complexPoint_injective) x i s t ht0 ht1
  simpa [fixedCore, twistedSpoke, fullTwist_inner n _ (complex_core_norm s)] using hd

end Topo.DiskArc.Geometry
