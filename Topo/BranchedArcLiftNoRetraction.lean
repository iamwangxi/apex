import Topo.BranchedArcLiftResults
import Topo.DiskHomotopyClassification

/-! A kernel proof of the two-dimensional no-retraction obstruction,
using Mathlib's ordinary exponential covering and convex contractibility. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open DiskArc.Geometry

/-- The unit circle has no continuous single-valued complex logarithm. -/
theorem circle_has_no_continuous_logarithm (g : C(Circle, ℂ)) :
    ¬ (∀ z, Complex.exp (g z) = (z : ℂ)) := by
  intro hg
  let r : unitInterval → ℂ := fun t ↦ g (closeInterval t)
  let s : unitInterval → ℂ := fun t ↦ g 1 + ((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I
  have hr : Continuous r := g.continuous.comp closeInterval_continuous
  have hs : Continuous s := by dsimp [s]; fun_prop
  have he : expCover ∘ r = expCover ∘ s := by
    funext t
    apply Subtype.ext
    change Complex.exp (g (closeInterval t)) = Complex.exp (g 1 + _)
    rw [hg, Complex.exp_add, hg 1]
    simp only [Circle.coe_one, one_mul]
    change (unitCircleHomeo (t : ℝ) : ℂ) = _
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hz : r 0 = s 0 := by simp [r, s]
  have heq := expCover_covering.eq_of_comp_eq hr hs he 0 hz
  have h1 := congrFun heq 1
  have hi := congrArg Complex.im h1
  simp [r, s, Complex.mul_im] at hi

/-- A continuous map from the closed disk cannot restrict to the identity
on the entire boundary circle. This theorem has no classical input parameter. -/
theorem disk_has_no_circle_retraction (r : C(GenusTwo.Disk, Circle)) :
    ¬ (∀ z : Circle, r (GenusTwo.boundaryPoint z) = z) := by
  intro hr
  let a : C(GenusTwo.Disk, PuncturedPlane) :=
    ⟨fun x ↦ ⟨r x, Circle.coe_ne_zero _⟩,
      (continuous_subtype_val.comp r.continuous).subtype_mk _⟩
  let zeroPoint : GenusTwo.Disk := ⟨0, by simp⟩
  let H : C(unitInterval × GenusTwo.Disk, PuncturedPlane) :=
    ⟨fun q ↦ a ⟨(q.1 : ℝ) • (q.2 : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg q.1.2.1]
      have hn : ‖(q.2 : ℂ)‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using q.2.2
      exact (mul_le_of_le_one_left (norm_nonneg _) q.1.2.2).trans hn⟩, by
      apply a.continuous.comp
      apply Continuous.subtype_mk
      fun_prop⟩
  let v : ℂ := Complex.log (r zeroPoint)
  let f0 : C(GenusTwo.Disk, ℂ) := .const _ v
  have h0 : ∀ x, H (0, x) = expCover (f0 x) := by
    intro x
    apply Subtype.ext
    simp [H, a, f0, v, zeroPoint, expCover, Complex.exp_log (Circle.coe_ne_zero _)]
  let F := expCover_covering.liftHomotopy H f0 h0
  let f : C(GenusTwo.Disk, ℂ) :=
    ⟨fun x ↦ F (1, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hf : expCover ∘ f = a := by
    funext x
    have h := congrFun (expCover_covering.liftHomotopy_lifts H f0 h0) (1, x)
    simpa [f, F, H] using h
  let g : C(Circle, ℂ) :=
    ⟨f ∘ GenusTwo.boundaryPoint, f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  apply circle_has_no_continuous_logarithm g
  intro z
  have h := congrFun hf (GenusTwo.boundaryPoint z)
  have hv := congrArg Subtype.val h
  simpa only [g, ContinuousMap.coe_mk, Function.comp_apply, expCover, a,
    hr z] using hv

end Topo.GenusTwoPreimages
