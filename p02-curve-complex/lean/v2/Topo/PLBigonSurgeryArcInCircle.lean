import Topo.PLBigonSurgeryGlue
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs in the circle have angular parametrizations

An embedded interval in the unit circle lifts, through the covering `ℝ → AddCircle (2π) ≅ Circle`,
to a strictly monotone angle function of total variation `< 2π`.  This is the circle-order input
needed to read boundary arcs of a disk chart as angular intervals.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery

theorem arc_in_circle (η : C(unitInterval, Circle)) (hη : Function.Injective η) :
    ∃ ψ : C(unitInterval, ℝ), (StrictMono ψ ∨ StrictAnti ψ) ∧
      (∀ t, η t = Circle.exp (ψ t)) ∧ |ψ 1 - ψ 0| < 2 * π := by
  let Φ : AddCircle (2 * π) ≃ₜ Circle := AddCircle.homeomorphCircle'
  let γ : C(unitInterval, AddCircle (2 * π)) :=
    ⟨Φ.symm ∘ η, Φ.symm.continuous.comp η.continuous⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (2 * π)) (γ 0)
  have cov : IsCoveringMap (QuotientAddGroup.mk : ℝ → AddCircle (2 * π)) :=
    AddCircle.isCoveringMap_coe (2 * π)
  let ψ : C(unitInterval, ℝ) := cov.liftPath γ e he.symm
  have hψ : ∀ t, ((ψ t : ℝ) : AddCircle (2 * π)) = γ t := fun t ↦
    congrFun (cov.liftPath_lifts γ e he.symm) t
  have hΦ : ∀ x : ℝ, Φ ((x : ℝ) : AddCircle (2 * π)) = Circle.exp x := fun x ↦
    AddCircle.homeomorphCircle'_apply_mk x
  have hexp : ∀ t, η t = Circle.exp (ψ t) := by
    intro t
    rw [← hΦ, hψ t]
    change η t = Φ (Φ.symm (η t))
    simp
  have hinj : Function.Injective ψ := by
    intro s t h
    apply hη
    rw [hexp s, hexp t, h]
  have hmono := Continuous.strictMono_of_inj ψ.continuous hinj
  refine ⟨ψ, hmono, hexp, ?_⟩
  by_contra hge
  have hge' : 2 * π ≤ |ψ 1 - ψ 0| := not_lt.mp hge
  have h2pi : 0 < 2 * π := by positivity
  rcases hmono with hm | ha
  · have h01 : ψ 0 < ψ 1 := hm (by
      change (0 : ℝ) < 1
      norm_num)
    have hge2 : 2 * π ≤ ψ 1 - ψ 0 := by
      rw [abs_of_pos (by linarith)] at hge'
      exact hge'
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 ψ.continuous
      (show ψ 0 + 2 * π ∈ Set.Icc (ψ 0) (ψ 1) from ⟨by linarith, by linarith⟩)
    have hexp' : η t = η 0 := by
      rw [hexp t, hexp 0, ht]
      exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
    have ht0 : t = 0 := hη hexp'
    rw [ht0] at ht
    linarith
  · have h10 : ψ 1 < ψ 0 := ha (by
      change (0 : ℝ) < 1
      norm_num)
    have hge2 : 2 * π ≤ ψ 0 - ψ 1 := by
      rw [abs_of_neg (by linarith)] at hge'
      linarith
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 ψ.continuous
      (show ψ 0 - 2 * π ∈ Set.Icc (ψ 1) (ψ 0) from ⟨by linarith, by linarith⟩)
    have hexp' : η t = η 0 := by
      rw [hexp t, hexp 0, ht]
      exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
    have ht0 : t = 0 := hη hexp'
    rw [ht0] at ht
    linarith

end Topo.PLBigonSurgery
