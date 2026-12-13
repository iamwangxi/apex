import Topo.DiskTwistGeometry
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

/-!
# A real homotopy obstruction for two embedded disc spokes

Here q₂=0, q₁=1/4 and x=1. Radial spokes decrease in modulus from 1 to 1/4.
Their explicit logarithmic lifts end at log(1/4)+2πn i. Covering-map monodromy
proves that different integer twists are not homotopic relative to endpoints
in the punctured plane. Thus this obstruction is about actual continuous maps,
not equality of invented integer labels.
-/

noncomputable section

namespace Topo.DiskArc.Geometry

abbrev PuncturedPlane := {z : ℂ // z ≠ 0}

def expCover (z : ℂ) : PuncturedPlane := ⟨Complex.exp z, Complex.exp_ne_zero z⟩

theorem expCover_covering : IsCoveringMap expCover := Complex.isCoveringMap_exp

def radialRadius (t : unitInterval) : ℝ := 1 - 3 / 4 * (t : ℝ)

theorem radialRadius_bounds (t : unitInterval) :
    1 / 4 ≤ radialRadius t ∧ radialRadius t ≤ 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  dsimp [radialRadius]
  constructor <;> linarith

theorem radialRadius_pos (t : unitInterval) : 0 < radialRadius t := by
  linarith [(radialRadius_bounds t).1]

def radialSpoke (n : ℤ) (t : unitInterval) : ℂ := radialTwist n (radialRadius t : ℂ)

theorem radialSpoke_ne_zero (n : ℤ) (t : unitInterval) : radialSpoke n t ≠ 0 := by
  unfold radialSpoke radialTwist
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.ofReal_ne_zero.mpr (radialRadius_pos t).ne')

theorem continuous_radialSpoke (n : ℤ) : Continuous (radialSpoke n) := by
  unfold radialSpoke radialRadius
  exact (continuous_radialTwist n).comp (by fun_prop)

def windingCurve (n : ℤ) : C(unitInterval, PuncturedPlane) :=
  ⟨fun t ↦ ⟨radialSpoke n t, radialSpoke_ne_zero n t⟩,
    (continuous_radialSpoke n).subtype_mk _⟩

def logLift (n : ℤ) : C(unitInterval, ℂ) where
  toFun t := (Real.log (radialRadius t) : ℂ) +
    ((2 * Real.pi * (n : ℝ) * profile (radialRadius t) : ℝ) : ℂ) * Complex.I
  continuous_toFun := by
    have hr : Continuous radialRadius := by unfold radialRadius; fun_prop
    have hl : Continuous (fun t : unitInterval ↦ Real.log (radialRadius t)) :=
      hr.log (fun t ↦ (radialRadius_pos t).ne')
    fun_prop

theorem exp_logLift (n : ℤ) : expCover ∘ logLift n = windingCurve n := by
  funext t
  apply Subtype.ext
  change Complex.exp ((Real.log (radialRadius t) : ℂ) + _) = radialSpoke n t
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (radialRadius_pos t)]
  unfold radialSpoke radialTwist
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radialRadius_pos t)]
  exact mul_comm _ _

theorem logLift_zero (n : ℤ) : logLift n 0 = 0 := by
  norm_num [logLift, radialRadius, profile]

theorem windingCurve_zero (n : ℤ) : windingCurve n 0 = expCover 0 := by
  rw [← congrFun (exp_logLift n) 0]
  simp [logLift_zero]

theorem logLift_one_im (n : ℤ) : (logLift n 1).im = 2 * Real.pi * (n : ℝ) := by
  norm_num [logLift, radialRadius, profile]

theorem logLift_eq_liftPath (n : ℤ) :
    logLift n = expCover_covering.liftPath (windingCurve n) 0 (windingCurve_zero n) :=
  (expCover_covering.eq_liftPath_iff' (windingCurve_zero n)).mpr
    ⟨exp_logLift n, logLift_zero n⟩

/-- Distinct integer twists of actual embedded spokes are not endpoint-relative
homotopic in the complement of q₂. This is the homotopy obstruction needed to
show they cannot be ambient isotopic fixing the marked points. -/
theorem windingCurve_not_homotopic {n m : ℤ} (hnm : n ≠ m) :
    ¬ (windingCurve n).HomotopicRel (windingCurve m) {0, 1} := by
  intro h
  have he := expCover_covering.liftPath_apply_one_eq_of_homotopicRel h 0
    (windingCurve_zero n) (windingCurve_zero m)
  rw [← logLift_eq_liftPath n, ← logLift_eq_liftPath m] at he
  have hi := congrArg Complex.im he
  rw [logLift_one_im, logLift_one_im] at hi
  have hcast : (n : ℝ) = (m : ℝ) := mul_left_cancel₀ (by positivity) hi
  exact hnm (Int.cast_injective hcast)

def boundaryPoint : PuncturedPlane := ⟨1, by norm_num⟩
def targetPoint : PuncturedPlane := ⟨(1 / 4 : ℂ), by norm_num⟩

theorem windingCurve_source (n : ℤ) : windingCurve n 0 = boundaryPoint := by
  rw [windingCurve_zero]
  apply Subtype.ext
  simp [expCover, boundaryPoint]

theorem windingCurve_target (n : ℤ) : windingCurve n 1 = targetPoint := by
  apply Subtype.ext
  change radialTwist n (radialRadius 1 : ℂ) = 1 / 4
  norm_num [radialRadius]
  apply fullTwist_inner
  norm_num [Complex.norm_def]

def windingPath (n : ℤ) : Path boundaryPoint targetPoint where
  toContinuousMap := windingCurve n
  source' := windingCurve_source n
  target' := windingCurve_target n

/-- An injection into Mathlib's actual relative path-homotopy quotient. -/
theorem geometric_homotopy_classes_injective : Function.Injective
    (fun n : ℤ ↦ Path.Homotopic.Quotient.mk (windingPath n)) := by
  intro n m he
  by_contra hnm
  apply windingCurve_not_homotopic hnm
  exact Path.Homotopic.Quotient.exact he

theorem geometric_homotopy_classes_infinite : Set.Infinite
    (Set.range (fun n : ℤ ↦ Path.Homotopic.Quotient.mk (windingPath n))) :=
  Set.infinite_range_of_injective geometric_homotopy_classes_injective

theorem radialSpoke_embedding (n : ℤ) : Topology.IsClosedEmbedding (radialSpoke n) := by
  apply (continuous_radialSpoke n).isClosedEmbedding
  intro t s h
  apply Subtype.ext
  have hn := congrArg norm h
  simp only [radialSpoke, norm_radialTwist, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radialRadius_pos t), abs_of_pos (radialRadius_pos s)] at hn
  dsimp [radialRadius] at hn
  linarith

def radialCore (t : unitInterval) : ℂ := ((t : ℝ) / 4 : ℝ)

theorem radialCore_spoke_disjoint (n : ℤ) (s t : unitInterval) (ht1 : (t : ℝ) < 1) :
    radialCore s ≠ radialSpoke n t := by
  intro he
  have hn := congrArg norm he
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  simp only [radialCore, radialSpoke, norm_radialTwist, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (s : ℝ) / 4),
    abs_of_pos (radialRadius_pos t)] at hn
  dsimp [radialRadius] at hn
  linarith

theorem radial_two_spokes_sanity :
    ¬ (windingCurve 0).HomotopicRel (windingCurve 1) {0, 1} ∧
    (∀ s t : unitInterval, (t : ℝ) < 1 → radialCore s ≠ radialSpoke 0 t) ∧
    (∀ s t : unitInterval, (t : ℝ) < 1 → radialCore s ≠ radialSpoke 1 t) :=
  ⟨windingCurve_not_homotopic (by decide), radialCore_spoke_disjoint 0,
    radialCore_spoke_disjoint 1⟩

end Topo.DiskArc.Geometry
