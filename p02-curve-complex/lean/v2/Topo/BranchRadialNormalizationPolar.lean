import Topo.BranchPointIsotopyExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Explicit local normalization of two separated polar graphs.  The maps are
constructed, rather than supplied as a normalization or paper-lemma input.
The two ambient motions may be different, as in Convention 2.1. -/
noncomputable section
open Set Topology

namespace Topo.BranchRadialNormalization

def phase (a : ℝ) : ℂ := (Circle.exp a : ℂ)
def polar (r a : ℝ) : ℂ := (r : ℂ) * phase a

@[simp] theorem norm_phase (a : ℝ) : ‖phase a‖ = 1 := Circle.norm_coe _
@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_pi : phase Real.pi = -1 := by
  simp [phase, Circle.coe_exp, Complex.exp_pi_mul_I]
theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp [phase, Circle.exp_add]
@[simp] theorem norm_polar (r a : ℝ) : ‖polar r a‖ = |r| := by
  simp [polar, norm_mul, Complex.norm_real, Real.norm_eq_abs]
@[simp] theorem polar_zero (a : ℝ) : polar 0 a = 0 := by simp [polar]

def cutoff (R r : ℝ) : ℝ := max 0 (min 1 (2 - 3 * r / R))
theorem continuous_cutoff (R : ℝ) : Continuous (cutoff R) := by
  unfold cutoff; fun_prop
theorem cutoff_bounds (R r : ℝ) : 0 ≤ cutoff R r ∧ cutoff R r ≤ 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
theorem cutoff_inner {R r : ℝ} (hR : 0 < R) (hr : r ≤ R / 3) :
    cutoff R r = 1 := by
  unfold cutoff
  have hh : 3 * r / R ≤ 1 := (div_le_iff₀ hR).mpr (by linarith)
  rw [min_eq_left (by linarith)]
  norm_num
theorem cutoff_outer {R r : ℝ} (hR : 0 < R) (hr : 2 * R / 3 ≤ r) :
    cutoff R r = 0 := by
  unfold cutoff
  apply max_eq_left
  apply (min_le_right _ _).trans
  have : 2 ≤ 3 * r / R := (le_div_iff₀ hR).mpr (by linarith)
  linarith

def twist (d : ℝ → ℝ) (s : ℝ) (z : ℂ) : ℂ := phase (s * d ‖z‖) * z
@[simp] theorem norm_twist (d : ℝ → ℝ) (s : ℝ) (z : ℂ) :
    ‖twist d s z‖ = ‖z‖ := by simp [twist, norm_mul]
@[simp] theorem twist_zero (d : ℝ → ℝ) (z : ℂ) : twist d 0 z = z := by
  simp [twist]
@[simp] theorem twist_center (d : ℝ → ℝ) (s : ℝ) : twist d s 0 = 0 := by
  simp [twist]
theorem twist_add (d : ℝ → ℝ) (s t : ℝ) (z : ℂ) :
    twist d (s + t) z = twist d s (twist d t z) := by
  simp only [twist, norm_mul, norm_phase, one_mul]
  rw [add_mul, phase_add, mul_assoc]
theorem continuous_twist_family {d : ℝ → ℝ} (hd : Continuous d) :
    Continuous (fun p : ℂ × ℝ ↦ twist d p.2 p.1) := by
  unfold twist phase
  fun_prop

def twistHomeomorph (d : ℝ → ℝ) (hd : Continuous d) (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun := twist d s
  invFun := twist d (-s)
  left_inv z := by rw [← twist_add]; simp
  right_inv z := by rw [← twist_add]; simp
  continuous_toFun := (continuous_twist_family hd).comp
    (continuous_id.prodMk continuous_const)
  continuous_invFun := (continuous_twist_family hd).comp
    (continuous_id.prodMk continuous_const)

def twistIsotopy (d : ℝ → ℝ) (hd : Continuous d) : AmbientIsotopy ({0} : Set ℂ) where
  slice t := twistHomeomorph d hd t
  continuous := (continuous_twist_family hd).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  at_zero := twist_zero d
  fixed t z hz := by obtain rfl : z = 0 := hz; exact twist_center _ _

def graph (f : ℝ → ℝ) (R : ℝ) : Set ℂ :=
  {z | ∃ r ∈ Icc 0 R, z = polar r (f r)}

theorem graph_norm {f : ℝ → ℝ} {R : ℝ} {z : ℂ} (hz : z ∈ graph f R) :
    ‖z‖ ≤ R := by
  obtain ⟨r, hr, rfl⟩ := hz
  simpa [abs_of_nonneg hr.1] using hr.2
theorem center_mem_graph (f : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ∈ graph f R := ⟨0, ⟨le_rfl, hR⟩, by simp⟩
theorem twist_polar {r : ℝ} (hr : 0 ≤ r) (f : ℝ → ℝ) (d : ℝ → ℝ) (s : ℝ) :
    twist d s (polar r (f r)) = polar r (f r + s * d r) := by
  rw [twist, norm_polar, abs_of_nonneg hr]
  simp only [polar, phase_add]
  ring
theorem twist_image_graph (f d : ℝ → ℝ) (s R : ℝ) :
    twist d s '' graph f R = graph (fun r ↦ f r + s * d r) R := by
  ext z
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, twist_polar hr.1 f d s⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨polar r (f r), ⟨r, hr, rfl⟩, twist_polar hr.1 f d s⟩

theorem phase_ne_of_gap {a b : ℝ} (h0 : 0 < a - b) (h1 : a - b < 2 * Real.pi) :
    phase a ≠ phase b := by
  intro he
  have he' : Circle.exp a = Circle.exp b := Subtype.ext he
  have hab := Circle.exp_injOn_Ico (a := b) (b := b + 2 * Real.pi)
    (by linarith) (show a ∈ Ico b (b + 2 * Real.pi) by constructor <;> linarith)
    (show b ∈ Ico b (b + 2 * Real.pi) by
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩) he'
  linarith

theorem graph_inter_eq_center {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hgap : ∀ r, 0 < r → r ≤ R → 0 < f r - g r ∧ f r - g r < 2 * Real.pi) :
    graph f R ∩ graph g R = {0} := by
  ext z
  constructor
  · rintro ⟨⟨r, hr, hz⟩, ⟨s, hs, hz'⟩⟩
    have hrs : r = s := by
      have := congrArg norm (hz.symm.trans hz')
      simpa only [norm_polar, abs_of_nonneg hr.1, abs_of_nonneg hs.1] using this
    subst s
    by_cases h : r = 0
    · simp [h] at hz; exact hz
    have hp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm h)
    have he : phase (f r) = phase (g r) :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h) (hz.symm.trans hz')
    exact (phase_ne_of_gap (hgap r hp hr.2).1 (hgap r hp hr.2).2 he).elim
  · rintro rfl
    exact ⟨center_mem_graph f hR, center_mem_graph g hR⟩

def normalizeAngle (R : ℝ) (f : ℝ → ℝ) (a : ℝ) (t : ℝ) (r : ℝ) : ℝ :=
  f r + t * (cutoff R r * (a - f r))

theorem normalize_gap {R : ℝ} {f g : ℝ → ℝ} (t : unitInterval) {r : ℝ}
    (hg : 0 < f r - g r ∧ f r - g r < 2 * Real.pi) :
    0 < normalizeAngle R f Real.pi t r - normalizeAngle R g 0 t r ∧
      normalizeAngle R f Real.pi t r - normalizeAngle R g 0 t r < 2 * Real.pi := by
  have hc := cutoff_bounds R r
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hu0 : 0 ≤ (t : ℝ) * cutoff R r := mul_nonneg ht0 hc.1
  have hu1 : (t : ℝ) * cutoff R r ≤ 1 := by nlinarith
  have hid : normalizeAngle R f Real.pi t r - normalizeAngle R g 0 t r =
      (1 - (t : ℝ) * cutoff R r) * (f r - g r) +
        (t : ℝ) * cutoff R r * Real.pi := by unfold normalizeAngle; ring
  rw [hid]
  constructor
  · by_cases hu : (t : ℝ) * cutoff R r = 1
    · simp [hu, Real.pi_pos]
    · have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hu1 hu)) hg.1
      have hn := mul_nonneg hu0 Real.pi_pos.le
      linarith
  · have he : (1 - (t : ℝ) * cutoff R r) *
        (2 * Real.pi - (f r - g r)) + (t : ℝ) * cutoff R r * Real.pi > 0 := by
      by_cases hu : (t : ℝ) * cutoff R r = 1
      · simp [hu, Real.pi_pos]
      · have := mul_pos (sub_pos.mpr (lt_of_le_of_ne hu1 hu)) (sub_pos.mpr hg.2)
        have := mul_nonneg hu0 Real.pi_pos.le
        linarith
    nlinarith

theorem normalize_inner {R r : ℝ} (hR : 0 < R) (hr : r ≤ R / 3)
    (f : ℝ → ℝ) (a : ℝ) : normalizeAngle R f a 1 r = a := by
  simp only [normalizeAngle, cutoff_inner hR hr, one_mul]
  ring

/-- A constructive plane-level theorem, including all intermediate times.
Tangency at the center is permitted: no positive lower bound on the gap is assumed. -/
theorem polar_normalization {R : ℝ} (hR : 0 < R) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (hgap : ∀ r, 0 < r → r ≤ R → 0 < f r - g r ∧ f r - g r < 2 * Real.pi) :
    ∃ H K : AmbientIsotopy ({0} : Set ℂ),
      (∀ t z, 2 * R / 3 ≤ ‖z‖ → H.slice t z = z ∧ K.slice t z = z) ∧
      (∀ t, H.slice t '' graph f R ∩ K.slice t '' graph g R = {0}) ∧
      H.slice 1 '' graph f (R / 3) = graph (fun _ ↦ Real.pi) (R / 3) ∧
      K.slice 1 '' graph g (R / 3) = graph (fun _ ↦ 0) (R / 3) := by
  let d := fun r ↦ cutoff R r * (Real.pi - f r)
  let e := fun r ↦ cutoff R r * (0 - g r)
  let H := twistIsotopy d ((continuous_cutoff R).mul (continuous_const.sub hf))
  let K := twistIsotopy e ((continuous_cutoff R).mul (continuous_const.sub hg))
  refine ⟨H, K, ?_, ?_, ?_, ?_⟩
  · intro t z hz
    change twist d t z = z ∧ twist e t z = z
    simp [twist, d, e, cutoff_outer hR hz]
  · intro t
    change twist d t '' graph f R ∩ twist e t '' graph g R = {0}
    rw [twist_image_graph, twist_image_graph]
    exact graph_inter_eq_center hR.le (fun r hr0 hrR ↦ normalize_gap t (hgap r hr0 hrR))
  · change twist d 1 '' graph f (R / 3) = _
    rw [twist_image_graph]
    ext z
    simp only [graph, mem_setOf_eq]
    constructor <;> rintro ⟨r, hr, rfl⟩
    · exact ⟨r, hr, congrArg (polar r) (normalize_inner hR hr.2 f Real.pi)⟩
    · exact ⟨r, hr, (congrArg (polar r) (normalize_inner hR hr.2 f Real.pi)).symm⟩
  · change twist e 1 '' graph g (R / 3) = _
    rw [twist_image_graph]
    ext z
    simp only [graph, mem_setOf_eq]
    constructor <;> rintro ⟨r, hr, rfl⟩
    · exact ⟨r, hr, congrArg (polar r) (normalize_inner hR hr.2 g 0)⟩
    · exact ⟨r, hr, (congrArg (polar r) (normalize_inner hR hr.2 g 0)).symm⟩

end Topo.BranchRadialNormalization
