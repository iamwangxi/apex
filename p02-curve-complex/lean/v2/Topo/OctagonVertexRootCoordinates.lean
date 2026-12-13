import Topo.OctagonHolomorphicSeams
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Continuous fourth-root coordinates on each of the eight concrete corner sectors. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.HolomorphicCoordinates

def cornerLogParameter (p : halfDiamond) : ℂ :=
  -(Real.log (1 - p.1.2.1) : ℂ) - (2 * Real.pi * p.1.1.1 / 8 : ℝ) * Complex.I

def cornerPhase (i : Fin 8) : ℂ :=
  Complex.exp ((Real.pi * (i : ℝ) / 4 + Real.pi / 8 : ℝ) * Complex.I)

def cornerRoot (i : Fin 8) (p : halfDiamond) : ℂ :=
  cornerPhase i * cornerLogParameter p ^ (1 / 4 : ℂ)

theorem cornerLogParameter_re (p : halfDiamond) :
    (cornerLogParameter p).re = -Real.log (1 - p.1.2.1) := by
  simp [cornerLogParameter]

theorem cornerLogParameter_im (p : halfDiamond) :
    (cornerLogParameter p).im = -(2 * Real.pi * p.1.1.1 / 8) := by
  simp [cornerLogParameter]

theorem cornerLogParameter_re_nonneg (p : halfDiamond) :
    0 ≤ (cornerLogParameter p).re := by
  rw [cornerLogParameter_re]
  apply neg_nonneg.mpr
  exact Real.log_nonpos (by linarith [p.1.2.2.2]) (by linarith [p.1.2.2.1])

theorem cornerLogParameter_continuous : Continuous cornerLogParameter := by
  have hr : Continuous (fun p : halfDiamond ↦ 1 - p.1.2.1) := by fun_prop
  have hl := hr.log (fun p ↦ ne_of_gt (by linarith [p.1.2.2.2]))
  exact (Complex.continuous_ofReal.comp hl).neg.sub
    ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)

theorem cornerLogParameter_injective : Function.Injective cornerLogParameter := by
  intro p q h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [cornerLogParameter_re, cornerLogParameter_re] at hr
  rw [cornerLogParameter_im, cornerLogParameter_im] at hi
  have hv : p.1.2.1 = q.1.2.1 := by
    have he := Real.log_injOn_pos
      (by change 0 < 1 - p.1.2.1; linarith [p.1.2.2.2])
      (by change 0 < 1 - q.1.2.1; linarith [q.1.2.2.2]) (by linarith [hr])
    linarith
  have hu : p.1.1.1 = q.1.1.1 := by nlinarith [Real.pi_pos]
  exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))

theorem cornerPhase_ne_zero (i : Fin 8) : cornerPhase i ≠ 0 := Complex.exp_ne_zero _

theorem cornerRoot_continuous (i : Fin 8) : Continuous (cornerRoot i) := by
  apply continuous_const.mul
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (cornerLogParameter_re_nonneg p)) (by norm_num : 0 < (1 / 4 : ℂ).re)).comp
    cornerLogParameter_continuous.continuousAt

theorem fourthRoot_fourth (z : ℂ) : (z ^ (1 / 4 : ℂ)) ^ (4 : ℕ) = z := by
  simpa only [one_div, Nat.cast_ofNat] using
    Complex.cpow_nat_inv_pow z (by norm_num : (4 : ℕ) ≠ 0)

theorem cornerRoot_injective (i : Fin 8) : Function.Injective (cornerRoot i) := by
  intro p q h
  apply cornerLogParameter_injective
  have he : cornerLogParameter p ^ (1 / 4 : ℂ) = cornerLogParameter q ^ (1 / 4 : ℂ) :=
    mul_left_cancel₀ (cornerPhase_ne_zero i) h
  simpa only [fourthRoot_fourth] using congrArg (fun z : ℂ ↦ z ^ (4 : ℕ)) he

theorem cornerRoot_isClosedEmbedding (i : Fin 8) : IsClosedEmbedding (cornerRoot i) :=
  (cornerRoot_continuous i).isClosedEmbedding (cornerRoot_injective i)

/-- The parameter is the negative local logarithm of the original corner point. -/
theorem cornerDiskMap_div_vertex (k : Fin 8) (p : halfDiamond) :
    (cornerDiskMap k p).1 / (vertex k).1 =
      ((1 - p.1.2.1 : ℝ) : ℂ) *
        Complex.exp ((2 * Real.pi * p.1.1.1 / 8 : ℝ) * Complex.I) := by
  rw [cornerDiskMap_complex]
  have hv : (vertex k).1 = Complex.exp ((2 * Real.pi * (k : ℝ) / 8 : ℝ) * Complex.I) := by
    simpa [vertex] using edge_coe k 0
  rw [hv, Circle.coe_exp]
  have he : ((2 * Real.pi * ((k : ℝ) + p.1.1.1) / 8 : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (k : ℝ) / 8 : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi * p.1.1.1 / 8 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add]
  change ((1 - p.1.2.1 : ℝ) : ℂ) * (_ * _) / _ = _
  field_simp

theorem cornerLogParameter_eq_neg_log (k : Fin 8) (p : halfDiamond) :
    cornerLogParameter p = -Complex.log ((cornerDiskMap k p).1 / (vertex k).1) := by
  rw [cornerDiskMap_div_vertex]
  have hr : 0 < 1 - p.1.2.1 := by linarith [p.1.2.2.2]
  rw [Complex.log_ofReal_mul hr (Complex.exp_ne_zero _), Complex.log_exp]
  · simp only [cornerLogParameter]
    push_cast
    ring
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    nlinarith [p.1.1.2.1, Real.pi_pos]
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    nlinarith [p.1.1.2.2, Real.pi_pos]

/-- The branch formula used on a regular part of a corner. -/
def regularCornerRoot (i k : Fin 8) (z : ℂ) : ℂ :=
  cornerPhase i * (-Complex.log (z / (vertex k).1)) ^ (1 / 4 : ℂ)

def regularCornerDomain (k : Fin 8) : Set ℂ :=
  {z | z / (vertex k).1 ∈ Complex.slitPlane ∧
    -Complex.log (z / (vertex k).1) ∈ Complex.slitPlane}

theorem regularCornerRoot_on_sector (i k : Fin 8) (p : halfDiamond) :
    regularCornerRoot i k (cornerDiskMap k p).1 = cornerRoot i p := by
  rw [regularCornerRoot, ← cornerLogParameter_eq_neg_log, cornerRoot]

theorem regularCornerRoot_differentiableOn (i k : Fin 8) :
    DifferentiableOn ℂ (regularCornerRoot i k) (regularCornerDomain k) := by
  intro z hz
  have hd : DifferentiableAt ℂ (fun z : ℂ ↦ z / (vertex k).1) z :=
    differentiableAt_id.div_const _
  have hl := (hd.clog hz.1).neg
  exact (differentiableAt_const (cornerPhase i)).mul
    ((Complex.hasStrictDerivAt_cpow_const hz.2).hasDerivAt.differentiableAt.comp z hl)
    |>.differentiableWithinAt

theorem regularCornerRoot_analyticOnNhd (i k : Fin 8) :
    AnalyticOnNhd ℂ (regularCornerRoot i k) (regularCornerDomain k) := by
  intro z hz
  have hl : AnalyticAt ℂ (fun z : ℂ ↦ -Complex.log (z / (vertex k).1)) z :=
    (analyticAt_id.div_const.clog hz.1).neg
  exact analyticAt_const.mul (hl.cpow analyticAt_const hz.2)

theorem regularCornerRoot_contDiffOn (i k : Fin 8) :
    ContDiffOn ℂ ω (regularCornerRoot i k) (regularCornerDomain k) := by
  intro z hz
  exact ((regularCornerRoot_analyticOnNhd i k z hz).contDiffAt).contDiffWithinAt

theorem imaginaryFourthRoot (r : ℝ) (hr : 0 ≤ r) :
    ((r : ℂ) * Complex.I) ^ (1 / 4 : ℂ) =
      (r : ℂ) ^ (1 / 4 : ℂ) * Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) := by
  by_cases hz : r = 0
  · subst r; simp
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hz) Complex.I_ne_zero),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hz),
    Complex.log_ofReal_mul hr' Complex.I_ne_zero, Complex.log_I, add_mul, Complex.exp_add]
  rw [← Complex.ofReal_log hr]
  congr 2 <;> push_cast <;> ring

theorem negativeImaginaryFourthRoot (r : ℝ) (hr : 0 ≤ r) :
    ((r : ℂ) * (-Complex.I)) ^ (1 / 4 : ℂ) =
      (r : ℂ) ^ (1 / 4 : ℂ) * Complex.exp ((-Real.pi / 8 : ℝ) * Complex.I) := by
  by_cases hz : r = 0
  · subst r; simp
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  rw [Complex.cpow_def_of_ne_zero
      (mul_ne_zero (by exact_mod_cast hz) (neg_ne_zero.mpr Complex.I_ne_zero)),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hz),
    Complex.log_ofReal_mul hr' (neg_ne_zero.mpr Complex.I_ne_zero),
    Complex.log_neg_I, add_mul, Complex.exp_add]
  rw [← Complex.ofReal_log hr]
  congr 2 <;> push_cast <;> ring

theorem cornerPhase_seam (i : Fin 8) :
    cornerPhase i * Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) =
      cornerPhase (i + 1) * Complex.exp ((-Real.pi / 8 : ℝ) * Complex.I) := by
  unfold cornerPhase
  rw [← Complex.exp_add, ← Complex.exp_add]
  by_cases hi : i = 7
  · subst i
    rw [show ((7 : Fin 8) : ℝ) = 7 by norm_num,
      show ((7 + 1 : Fin 8) : ℝ) = 0 by norm_num]
    rw [show ((Real.pi * (7 : ℝ) / 4 + Real.pi / 8 : ℝ) : ℂ) * Complex.I +
      ((Real.pi / 8 : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
    rw [show ((Real.pi * (0 : ℝ) / 4 + Real.pi / 8 : ℝ) : ℂ) * Complex.I +
      ((-Real.pi / 8 : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring]
    simp [Complex.exp_two_pi_mul_I]
  · have hv : ((i + 1 : Fin 8) : ℝ) = (i : ℝ) + 1 := by
      have hval : (i + 1).val = i.val + 1 := by omega
      simp only [hval, Nat.cast_add, Nat.cast_one]
    rw [hv]
    congr 1
    push_cast
    ring

theorem cornerRoot_outgoing (i : Fin 8) (s : CornerDepth) :
    cornerRoot i (outgoingCornerPoint s) =
      cornerPhase i * ((2 * Real.pi * s.1 / 8 : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.exp ((-Real.pi / 8 : ℝ) * Complex.I) := by
  have hp : cornerLogParameter (outgoingCornerPoint s) =
      ((2 * Real.pi * s.1 / 8 : ℝ) : ℂ) * (-Complex.I) := by
    simp [cornerLogParameter, outgoingCornerPoint]
  rw [cornerRoot, hp, negativeImaginaryFourthRoot _
    (div_nonneg (mul_nonneg (by positivity) s.2.1) (by norm_num))]
  ring

theorem cornerRoot_incoming (i : Fin 8) (s : CornerDepth) :
    cornerRoot i (incomingCornerPoint s) =
      cornerPhase i * ((2 * Real.pi * s.1 / 8 : ℝ) : ℂ) ^ (1 / 4 : ℂ) *
        Complex.exp ((Real.pi / 8 : ℝ) * Complex.I) := by
  have hp : cornerLogParameter (incomingCornerPoint s) =
      ((2 * Real.pi * s.1 / 8 : ℝ) : ℂ) * Complex.I := by
    simp [cornerLogParameter, incomingCornerPoint]
    push_cast
    ring
  rw [cornerRoot, hp, imaginaryFourthRoot _
    (div_nonneg (mul_nonneg (by positivity) s.2.1) (by norm_num))]
  ring

/-- Adjacent root sectors agree on exactly the identified incoming/outgoing ray. -/
theorem cornerRoot_seam (i : Fin 8) (s : CornerDepth) :
    cornerRoot i (incomingCornerPoint s) = cornerRoot (i + 1) (outgoingCornerPoint s) := by
  rw [cornerRoot_incoming, cornerRoot_outgoing]
  calc
    _ = (cornerPhase i * Complex.exp ((Real.pi / 8 : ℝ) * Complex.I)) *
        ((2 * Real.pi * s.1 / 8 : ℝ) : ℂ) ^ (1 / 4 : ℂ) := by ring
    _ = _ := by rw [cornerPhase_seam]; ring

def triangleRoot (i : Fin 8) (p : cornerTriangle) : ℂ :=
  cornerRoot i (triangleToDiamond p)

theorem triangleRoot_continuous (i : Fin 8) : Continuous (triangleRoot i) :=
  (cornerRoot_continuous i).comp diamondTriangleHomeomorph.symm.continuous

theorem triangleRoot_normal {i j : Fin 8} {p q : cornerTriangle}
    (h : TriangleNormal i j p q) : triangleRoot i p = triangleRoot j q := by
  unfold TriangleNormal at h
  rcases h with ⟨rfl, rfl⟩ | ⟨hij, hp, hq, hs⟩ | ⟨hji, hp, hq, hs⟩ | ⟨hp₁, hp₂, hq₁, hq₂⟩
  · rfl
  · subst j
    unfold triangleRoot
    rw [triangleToDiamond_first_zero p hp, triangleToDiamond_second_zero q hq]
    have hs' : p.1.2 = q.1.1 := Subtype.ext hs
    rw [← hs']
    exact cornerRoot_seam i p.1.2
  · subst i
    unfold triangleRoot
    rw [triangleToDiamond_second_zero p hp, triangleToDiamond_first_zero q hq]
    have hs' : p.1.1 = q.1.2 := Subtype.ext hs
    rw [hs']
    exact (cornerRoot_seam j q.1.2).symm
  · unfold triangleRoot
    rw [triangleToDiamond_second_zero p hp₂, triangleToDiamond_second_zero q hq₂,
      cornerRoot_outgoing, cornerRoot_outgoing, hp₁, hq₁]
    simp

/-- The eight fourth-root pieces descend to the already constructed topological vertex square. -/
def vertexRootMap (z : VertexSquare) : ℂ :=
  triangleRoot (Classical.choose (triangleSquareMap_surjective z)).1
    (Classical.choose (triangleSquareMap_surjective z)).2

theorem vertexRootMap_squareMap (p : Fin 8 × cornerTriangle) :
    vertexRootMap (triangleSquareMap p) = triangleRoot p.1 p.2 := by
  unfold vertexRootMap
  let q := Classical.choose (triangleSquareMap_surjective (triangleSquareMap p))
  have hq : triangleSquareMap q = triangleSquareMap p :=
    Classical.choose_spec (triangleSquareMap_surjective (triangleSquareMap p))
  have he : trianglePlot q.1 q.2 = trianglePlot p.1 p.2 :=
    congrArg (fun z : VertexSquare ↦ (z.1.1, z.2.1)) hq
  exact triangleRoot_normal (trianglePlot_eq_normal q.1 p.1 q.2 p.2 he)

theorem vertexRootMap_continuous : Continuous vertexRootMap := by
  have hquot := IsQuotientMap.of_surjective_continuous triangleSquareMap_surjective
    triangleSquareMap_continuous
  apply hquot.continuous_iff.mpr
  have hc : Continuous (fun p : Fin 8 × cornerTriangle ↦ triangleRoot p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr triangleRoot_continuous
  exact hc.congr (fun p ↦ (vertexRootMap_squareMap p).symm)

theorem cornerPhase_fourth (i : Fin 8) :
    cornerPhase i ^ (4 : ℕ) = (-1 : ℂ) ^ i.val * Complex.I := by
  rw [cornerPhase, ← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  have he : (4 : ℂ) * (((Real.pi * (i : ℝ) / 4 + Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
      (i.val : ℂ) * (Real.pi * Complex.I) + (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_mul_I,
    Complex.exp_pi_div_two_mul_I]

theorem cornerPhase_fourth_cases (i : Fin 8) :
    cornerPhase i ^ (4 : ℕ) = Complex.I ∨ cornerPhase i ^ (4 : ℕ) = -Complex.I := by
  rw [cornerPhase_fourth]
  fin_cases i <;> norm_num

theorem cornerPhase_injective : Function.Injective cornerPhase := by
  intro i j h
  have hi : (i : ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
  have hj : (j : ℝ) ≤ 7 := by exact_mod_cast (show j.val ≤ 7 by omega)
  have he : Circle.exp (2 * Real.pi * ((i : ℝ) + 1 / 2) / 8) =
      Circle.exp (2 * Real.pi * ((j : ℝ) + 1 / 2) / 8) := by
    apply Circle.ext
    simp only [Circle.coe_exp]
    convert h using 1 <;> congr 1 <;> push_cast <;> ring
  rcases (octagon_exp_eq
    (by constructor; positivity; linarith : (i : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) 8)
    (by constructor; positivity; linarith : (j : ℝ) + 1 / 2 ∈ Icc (0 : ℝ) 8)).mp he with he | he | he
  · apply Fin.ext
    exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)
  · have hn : 0 ≤ (i : ℝ) := by positivity
    linarith [he.1]
  · have hn : 0 ≤ (j : ℝ) := by positivity
    linarith [he.2]

theorem cornerLogParameter_re_zero_iff (p : halfDiamond) :
    (cornerLogParameter p).re = 0 ↔ p.1.2.1 = 0 := by
  rw [cornerLogParameter_re, neg_eq_zero, Real.log_eq_zero]
  constructor
  · rintro (he | he | he) <;> linarith [p.1.2.2.1, p.1.2.2.2]
  · intro he; right; left; simp [he]

theorem cornerRoot_eq_same_point (i j : Fin 8) (p : halfDiamond)
    (hp : cornerLogParameter p ≠ 0) (h : cornerRoot i p = cornerRoot j p) : i = j := by
  apply cornerPhase_injective
  have hr : cornerLogParameter p ^ (1 / 4 : ℂ) ≠ 0 := by
    simp [Complex.cpow_eq_zero_iff, hp]
  exact mul_right_cancel₀ hr h

theorem cornerLogParameter_eq_or_neg_of_root_eq (i j : Fin 8) (p q : halfDiamond)
    (h : cornerRoot i p = cornerRoot j q) :
    cornerLogParameter p = cornerLogParameter q ∨ cornerLogParameter p = -cornerLogParameter q := by
  have he := congrArg (fun z : ℂ ↦ z ^ (4 : ℕ)) h
  simp only [cornerRoot, mul_pow, fourthRoot_fourth] at he
  rcases cornerPhase_fourth_cases i with hi | hi <;>
    rcases cornerPhase_fourth_cases j with hj | hj <;> rw [hi, hj] at he
  · exact Or.inl (mul_left_cancel₀ Complex.I_ne_zero he)
  · right
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa only [mul_neg, neg_mul] using he
  · right
    apply mul_left_cancel₀ Complex.I_ne_zero
    simpa only [mul_neg, neg_mul, neg_neg] using congrArg Neg.neg he
  · exact Or.inl (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) he)

def cornerZeroDepth : CornerDepth := ⟨0, by norm_num⟩
def cornerOrigin : halfDiamond := outgoingCornerPoint cornerZeroDepth

theorem cornerOrigin_parameter : cornerLogParameter cornerOrigin = 0 := by
  simp [cornerOrigin, cornerZeroDepth, outgoingCornerPoint, cornerLogParameter]

theorem cornerRoot_zero_iff (i : Fin 8) (p : halfDiamond) :
    cornerRoot i p = 0 ↔ cornerLogParameter p = 0 := by
  simp [cornerRoot, mul_eq_zero, cornerPhase_ne_zero, Complex.cpow_eq_zero_iff]

theorem cornerOrigin_projection (i : Fin 8) :
    cornerMap (cornerOrder i) cornerOrigin = singularVertex := by
  rw [cornerOrigin, cornerMap_outgoing]
  have hz : cornerTime cornerZeroDepth = 0 := rfl
  rw [hz]
  exact vertex_projection _

/-- Equality of root coordinates introduces no additional identifications. -/
theorem cornerMap_eq_of_root_eq (i j : Fin 8) (p q : halfDiamond)
    (h : cornerRoot i p = cornerRoot j q) :
    cornerMap (cornerOrder i) p = cornerMap (cornerOrder j) q := by
  by_cases hp : cornerLogParameter p = 0
  · have hq : cornerLogParameter q = 0 :=
      (cornerRoot_zero_iff j q).mp (h.symm.trans ((cornerRoot_zero_iff i p).mpr hp))
    have hpo : p = cornerOrigin := cornerLogParameter_injective (hp.trans cornerOrigin_parameter.symm)
    have hqo : q = cornerOrigin := cornerLogParameter_injective (hq.trans cornerOrigin_parameter.symm)
    rw [hpo, hqo, cornerOrigin_projection, cornerOrigin_projection]
  rcases cornerLogParameter_eq_or_neg_of_root_eq i j p q h with he | he
  · have hpq := cornerLogParameter_injective he
    subst q
    have hij := cornerRoot_eq_same_point i j p hp h
    rw [hij]
  · have hr := congrArg Complex.re he
    rw [Complex.neg_re] at hr
    have hrp : (cornerLogParameter p).re = 0 := by
      linarith [cornerLogParameter_re_nonneg p, cornerLogParameter_re_nonneg q]
    have hrq : (cornerLogParameter q).re = 0 := by linarith
    have hdp := (cornerLogParameter_re_zero_iff p).mp hrp
    have hdq := (cornerLogParameter_re_zero_iff q).mp hrq
    have hi := congrArg Complex.im he
    rw [Complex.neg_im, cornerLogParameter_im, cornerLogParameter_im] at hi
    have hu : q.1.1.1 = -p.1.1.1 := by nlinarith [Real.pi_pos]
    by_cases hp0 : 0 ≤ p.1.1.1
    · let s : CornerDepth := ⟨p.1.1.1, hp0, p.1.1.2.2⟩
      have hpo : p = outgoingCornerPoint s := by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · rfl
        · exact hdp
      have hqi : q = incomingCornerPoint s := by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact hu
        · exact hdq
      have hh : cornerRoot i (outgoingCornerPoint s) = cornerRoot (j + 1) (outgoingCornerPoint s) := by
        rw [← cornerRoot_seam, ← hpo, ← hqi]
        exact h
      have hij := cornerRoot_eq_same_point i (j + 1) (outgoingCornerPoint s) (hpo ▸ hp) hh
      rw [hpo, hqi, hij]
      exact (cornerMap_seam j s).symm
    · let s : CornerDepth := ⟨-p.1.1.1, by linarith, by linarith [p.1.1.2.1]⟩
      have hpi : p = incomingCornerPoint s := by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · dsimp [incomingCornerPoint, s]; ring
        · exact hdp
      have hqo : q = outgoingCornerPoint s := by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · exact hu
        · exact hdq
      have hh : cornerRoot (i + 1) (incomingCornerPoint s) =
          cornerRoot j (incomingCornerPoint s) := by
        have h' := h
        rw [hpi, hqo, cornerRoot_seam] at h'
        have hij := cornerRoot_eq_same_point (i + 1) j (outgoingCornerPoint s)
          (by intro hz; exact hp (hpi ▸ by
            simpa [cornerLogParameter, incomingCornerPoint, outgoingCornerPoint, s] using hz)) h'
        rw [hij]
      have hij := cornerRoot_eq_same_point (i + 1) j (incomingCornerPoint s) (hpi ▸ hp) hh
      rw [hpi, hqo, ← hij]
      exact cornerMap_seam i s

theorem vertexRootMap_injective : Function.Injective vertexRootMap := by
  intro z w h
  obtain ⟨p, hp⟩ := triangleSquareMap_surjective z
  obtain ⟨q, hq⟩ := triangleSquareMap_surjective w
  have he : triangleRoot p.1 p.2 = triangleRoot q.1 q.2 := by
    rw [← vertexRootMap_squareMap, ← vertexRootMap_squareMap, hp, hq]
    exact h
  apply vertexSquareMap_injective
  rw [← hp, ← hq, vertexSquareMap_squareMap, vertexSquareMap_squareMap]
  exact cornerMap_eq_of_root_eq p.1 q.1 (triangleToDiamond p.2) (triangleToDiamond q.2) he

theorem vertexRootMap_isClosedEmbedding : IsClosedEmbedding vertexRootMap :=
  vertexRootMap_continuous.isClosedEmbedding vertexRootMap_injective

end Topo.GenusTwo.HolomorphicCoordinates
