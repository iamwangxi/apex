import Topo.TwistDictionaryInjectivity

/-! A factor-two sanity check: the quotient of ONE annular twist really
swaps the two branch points, so it is not already a full disk twist. -/
noncomputable section
open Set Topology

namespace Topo.TwistModel

theorem turn_half : turn half = -1 := by
  have he : 2 * Real.pi * (half : ℝ) = Real.pi := by
    change 2 * Real.pi * (1 / 2 : ℝ) = Real.pi
    ring
  rw [turn, he]
  apply Circle.coe_injective
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

theorem quotient_branch_distinct : q (1, half) ≠ q (-1, half) := by
  intro he
  rcases (q_eq_iff (1, half) (-1, half)).mp he with h | h
  · have hc := congrArg (fun x : Annulus ↦ (x.1 : ℂ)) h
    norm_num at hc
  · have hc := congrArg (fun x : Annulus ↦ (x.1 : ℂ)) h
    norm_num [flip] at hc

theorem quotientTwist_swaps_branches :
    quotientTwist (q (1, half)) = q (-1, half) ∧
      quotientTwist (q (-1, half)) = q (1, half) := by
  constructor <;> rw [quotientTwist_q] <;> simp [twist, turn_half]

theorem quotientTwist_nontrivial : quotientTwist ≠ Homeomorph.refl QuotientDisk := by
  intro he
  have hx := congrArg (fun f : QuotientDisk ≃ₜ QuotientDisk ↦ f (q (1, half))) he
  rw [quotientTwist_swaps_branches.1] at hx
  exact quotient_branch_distinct hx.symm

end Topo.TwistModel
