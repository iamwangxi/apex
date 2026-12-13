import Topo.BranchPointIsotopyExtension
import Mathlib.Topology.Algebra.GroupWithZero

/-! Unconditional, nonconstant checks for the local branched-square model.
These do not claim to construct a cover of the fixed genus-two polygon.
-/
noncomputable section
open Set Topology

namespace Topo.BranchedIsotopyLiftingExamples

/-- Rotation about a branch point; its departure directions are allowed to turn. -/
def rotation (a : ℝ) : AmbientIsotopy ({0} : Set ℂ) where
  slice t := Homeomorph.mulLeft₀ (Circle.exp (a * (t : ℝ)) : ℂ) (Circle.coe_ne_zero _)
  continuous := (continuous_subtype_val.comp (Circle.exp.continuous.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))).mul continuous_fst
  at_zero z := by simp
  fixed t z hz := by
    have hz' : z = 0 := hz
    simp [hz']

theorem rotation_square (a : ℝ) (t : unitInterval) (z : ℂ) :
    ((rotation a).slice t z) ^ 2 = (rotation (2 * a)).slice t (z ^ 2) := by
  have he : (Circle.exp (2 * a * (t : ℝ)) : ℂ) =
      (Circle.exp (a * (t : ℝ)) : ℂ) ^ 2 := by
    rw [show 2 * a * (t : ℝ) = a * (t : ℝ) + a * (t : ℝ) by ring]
    simp only [Circle.exp_add, Circle.coe_mul, pow_two]
  change ((Circle.exp (a * (t : ℝ)) : ℂ) * z) ^ 2 =
    (Circle.exp (2 * a * (t : ℝ)) : ℂ) * z ^ 2
  rw [mul_pow, he]

theorem upstairs_half_turn (z : ℂ) : (rotation Real.pi).slice 1 z = -z := by
  change (Circle.exp (Real.pi * (1 : unitInterval) : ℝ) : ℂ) * z = -z
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem downstairs_full_turn (z : ℂ) : (rotation (2 * Real.pi)).slice 1 z = z := by
  change (Circle.exp ((2 * Real.pi) * (1 : unitInterval) : ℝ) : ℂ) * z = z
  simp

/-- A downstairs loop ending at identity lifts to a nontrivial half-turn.
Both maps are ambient isotopies fixing the square-model branch point. -/
theorem half_turn_is_nontrivial :
    (rotation (2 * Real.pi)).slice 1 (1 : ℂ) = 1 ∧
      (rotation Real.pi).slice 1 (1 : ℂ) ≠ 1 := by
  rw [downstairs_full_turn, upstairs_half_turn]
  norm_num

theorem constant_isotopy_lifts_to_identity (C : GenusTwoCoverInputs.Cover)
    (hl : GenusTwoCoverInputs.UnbranchedHomotopyLifting) (t : unitInterval)
    (x : GenusTwo.Space) :
    (C.liftIsotopy hl (AmbientIsotopy.refl MarkedSphere.marks)).slice t x = x := by
  change C.liftMap hl (AmbientIsotopy.refl MarkedSphere.marks) (t, x) = x
  rw [C.liftMap_refl]
  rfl

end Topo.BranchedIsotopyLiftingExamples
