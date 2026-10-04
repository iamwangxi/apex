import Topo.OctagonConformalAtlas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Algebra.Polynomial.Roots

/-! Finite analytic branch selection for the concrete octagon transitions. -/
noncomputable section
open Set Topology Filter
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem eventually_eq_finite_branch {ι : Type*} [Finite ι]
    {f : ℂ → ℂ} {g : ι → ℂ → ℂ} {x : ℂ}
    (hf : ContinuousAt f x) (hg : ∀ i, ContinuousAt (g i) x)
    (hc : ∀ᶠ y in 𝓝 x, ∃ i, f y = g i y)
    (hs : ∀ i j, g i x = g j x → g i = g j) :
    ∃ i, f =ᶠ[𝓝 x] g i := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨i, hi⟩ := hc.self_of_nhds
  have hj : ∀ j, ∀ᶠ y in 𝓝 x, f y = g j y → g j = g i := by
    intro j
    by_cases he : f x = g j x
    · exact Eventually.of_forall (fun _ _ ↦ hs j i (he.symm.trans hi))
    · have hn := (hf.sub (hg j)).eventually_ne (sub_ne_zero.mpr he)
      filter_upwards [hn] with y hy hye
      exact (hy (sub_eq_zero.mpr hye)).elim
  refine ⟨i, ?_⟩
  filter_upwards [hc, eventually_all.mpr hj] with y hy hJ
  obtain ⟨j, hj⟩ := hy
  exact hj.trans (congrFun (hJ j hj) y)

abbrev EighthUnit := {a : ℂ // a ^ (8 : ℕ) = 1}

theorem eighthUnits_finite : Set.Finite {a : ℂ | a ^ (8 : ℕ) = 1} := by
  have h := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < (8 : ℕ)) (1 : ℂ))
  simpa [Polynomial.IsRoot, sub_eq_zero] using h

instance eighthUnitFintype : Fintype EighthUnit := eighthUnits_finite.fintype

theorem eighthUnit_ne_zero (a : EighthUnit) : a.1 ≠ 0 := by
  intro h
  have := a.2
  simp [h] at this

def branchSign (b : Bool) : ℂ := if b then Complex.I else -Complex.I

def rootBranch (a : EighthUnit) (b : Bool) (w : ℂ) : ℂ :=
  a.1 * Complex.exp (branchSign b * w ^ (4 : ℕ))

def rootBranchDerivative (a : EighthUnit) (b : Bool) (w : ℂ) : ℂ :=
  a.1 * (Complex.exp (branchSign b * w ^ (4 : ℕ)) *
    (branchSign b * (4 * w ^ (3 : ℕ))))

theorem branchSign_ne_zero (b : Bool) : branchSign b ≠ 0 := by
  cases b <;> simp [branchSign, Complex.I_ne_zero]

theorem branchSign_norm (b : Bool) : ‖branchSign b‖ = 1 := by
  cases b <;> simp [branchSign]

theorem rootBranch_hasDerivAt (a : EighthUnit) (b : Bool) (w : ℂ) :
    HasDerivAt (rootBranch a b) (rootBranchDerivative a b w) w := by
  convert (((hasDerivAt_pow 4 w).const_mul (branchSign b)).cexp.const_mul a.1) using 1 <;> rfl

theorem rootBranchDerivative_ne_zero (a : EighthUnit) (b : Bool) {w : ℂ} (hw : w ≠ 0) :
    rootBranchDerivative a b w ≠ 0 := by
  unfold rootBranchDerivative
  exact mul_ne_zero (eighthUnit_ne_zero a)
    (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (branchSign_ne_zero b) (mul_ne_zero (by norm_num) (pow_ne_zero 3 hw))))

theorem rootBranch_contDiff (a : EighthUnit) (b : Bool) :
    ContDiff ℂ ω (rootBranch a b) := by
  exact contDiff_const.mul (contDiff_const.mul (contDiff_id.pow 4)).cexp

theorem rootBranch_eighth (a : EighthUnit) (b : Bool) (w : ℂ) :
    rootBranch a b w ^ (8 : ℕ) = Complex.exp (8 * (branchSign b * w ^ (4 : ℕ))) := by
  rw [rootBranch, mul_pow, a.2, one_mul]
  simpa only [Nat.cast_ofNat] using (Complex.exp_nat_mul (branchSign b * w ^ (4 : ℕ)) 8).symm

theorem rootBranch_point_injective {w : ℂ} (hw : w ≠ 0) (hn : ‖w‖ < 1 / 2) :
    Function.Injective (fun p : EighthUnit × Bool ↦ rootBranch p.1 p.2 w) := by
  intro p q he
  have h8 := congrArg (fun z : ℂ ↦ z ^ (8 : ℕ)) he
  rw [rootBranch_eighth, rootBranch_eighth] at h8
  have hs : ‖w‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg w]
  have h4 : ‖w‖ ^ 4 < 1 / 16 := by nlinarith [sq_nonneg (‖w‖ ^ 2)]
  have hbound (b : Bool) : ‖8 * (branchSign b * w ^ (4 : ℕ))‖ < 1 := by
    rw [norm_mul, norm_mul, branchSign_norm, norm_pow]
    norm_num
    linarith
  have hexp : 8 * (branchSign p.2 * w ^ (4 : ℕ)) =
      8 * (branchSign q.2 * w ^ (4 : ℕ)) := by
    have hb (b : Bool) : -Real.pi < (8 * (branchSign b * w ^ (4 : ℕ))).im ∧
        (8 * (branchSign b * w ^ (4 : ℕ))).im ≤ Real.pi := by
      have hn := hbound b
      have hi := abs_le.mp (Complex.abs_im_le_norm (8 * (branchSign b * w ^ (4 : ℕ))))
      constructor <;> linarith [Real.two_le_pi]
    exact Complex.exp_inj_of_neg_pi_lt_of_le_pi
      (hb p.2).1 (hb p.2).2 (hb q.2).1 (hb q.2).2 h8
  have hsign : branchSign p.2 = branchSign q.2 := by
    have hz : w ^ (4 : ℕ) ≠ 0 := pow_ne_zero 4 hw
    apply mul_right_cancel₀ hz
    exact mul_left_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) hexp
  have hb : p.2 = q.2 := by
    cases hp : p.2 <;> cases hq : q.2
    all_goals
      first
      | rfl
      | have hi := congrArg Complex.im hsign
        norm_num [branchSign, hp, hq] at hi
  have ha : p.1 = q.1 := by
    apply Subtype.ext
    change p.1.1 * Complex.exp (branchSign p.2 * w ^ (4 : ℕ)) =
      q.1.1 * Complex.exp (branchSign q.2 * w ^ (4 : ℕ)) at he
    rw [hb] at he
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) he
  exact Prod.ext ha hb

theorem analyticGroupoid_of_local_derivatives (e : OpenPartialHomeomorph ℂ ℂ)
    (h : ∀ w ∈ e.source, ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt e d w ∧ ContDiffAt ℂ ω e w) :
    e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  have hf : ContDiffOn ℂ ω e e.source := by
    intro w hw
    obtain ⟨d, hd, hder, hcd⟩ := h w hw
    exact hcd.contDiffWithinAt
  have hg : ContDiffOn ℂ ω e.symm e.target := by
    intro w hw
    obtain ⟨d, hd, hder, hcd⟩ := h (e.symm w) (e.map_target hw)
    exact (e.contDiffAt_symm_deriv hd hw hder hcd).contDiffWithinAt
  constructor
  · simpa [contDiffPregroupoid, Function.comp_def] using hf
  · simpa [contDiffPregroupoid, Function.comp_def] using hg

theorem rootBranch_groupoid (e : OpenPartialHomeomorph ℂ ℂ)
    (hn : ∀ w ∈ e.source, ‖w‖ < 1 / 2) (hz : ∀ w ∈ e.source, w ≠ 0)
    (hv : ∀ w ∈ e.source, ∃ (a : EighthUnit) (b : Bool), e w = rootBranch a b w) :
    e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply analyticGroupoid_of_local_derivatives
  intro w hw
  have hc : ∀ᶠ y in 𝓝 w, ∃ p : EighthUnit × Bool, e y = rootBranch p.1 p.2 y := by
    filter_upwards [e.open_source.mem_nhds hw] with y hy
    obtain ⟨a, b, hab⟩ := hv y hy
    exact ⟨(a, b), hab⟩
  have hsep : ∀ i j : EighthUnit × Bool,
      rootBranch i.1 i.2 w = rootBranch j.1 j.2 w →
      rootBranch i.1 i.2 = rootBranch j.1 j.2 := by
    intro i j hij
    have he := rootBranch_point_injective (hz w hw) (hn w hw) hij
    rw [he]
  obtain ⟨p, hp⟩ := eventually_eq_finite_branch (e.continuousAt hw)
    (fun p : EighthUnit × Bool ↦ (rootBranch_contDiff p.1 p.2).continuous.continuousAt) hc
    hsep
  exact ⟨rootBranchDerivative p.1 p.2 w, rootBranchDerivative_ne_zero _ _ (hz w hw),
    (rootBranch_hasDerivAt p.1 p.2 w).congr_of_eventuallyEq hp,
    (rootBranch_contDiff p.1 p.2).contDiffAt.congr_of_eventuallyEq hp⟩

theorem identityInversion_groupoid (e : OpenPartialHomeomorph ℂ ℂ) (k : Fin 8)
    (hz : ∀ w ∈ e.source, w ≠ 0)
    (hfixed : ∀ w ∈ e.source, seamExchange k w ≠ w)
    (hv : ∀ w ∈ e.source, e w = w ∨ e w = seamExchange k w) :
    e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply analyticGroupoid_of_local_derivatives
  intro w hw
  let g : Bool → ℂ → ℂ := fun b ↦ if b then seamExchange k else id
  have hc : ∀ᶠ y in 𝓝 w, ∃ b, e y = g b y := by
    filter_upwards [e.open_source.mem_nhds hw] with y hy
    rcases hv y hy with he | he
    · exact ⟨false, he⟩
    · exact ⟨true, he⟩
  have hg : ∀ b, ContinuousAt (g b) w := by
    intro b
    cases b
    · exact continuousAt_id
    · exact (seamExchange_hasDerivAt k (hz w hw)).continuousAt
  have hs : ∀ i j, g i w = g j w → g i = g j := by
    intro i j he
    cases i <;> cases j
    · rfl
    · exact (hfixed w hw he.symm).elim
    · exact (hfixed w hw he).elim
    · rfl
  obtain ⟨b, hb⟩ := eventually_eq_finite_branch (e.continuousAt hw) hg hc hs
  cases b
  · exact ⟨1, one_ne_zero, (hasDerivAt_id w).congr_of_eventuallyEq hb,
      contDiff_id.contDiffAt.congr_of_eventuallyEq hb⟩
  · exact ⟨-seamFactor k / w ^ 2, seamExchange_derivative_ne_zero k (hz w hw),
      (seamExchange_hasDerivAt k (hz w hw)).congr_of_eventuallyEq hb,
      ((seamExchange_contDiffOn k ω).contDiffAt
        (isOpen_compl_singleton.mem_nhds (hz w hw))).congr_of_eventuallyEq hb⟩

end Topo.GenusTwo.AnalyticTransitions
