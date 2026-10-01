import Topo.LoopPathAlgebra

/-! Continuous coordinates on a circle cut at its actual marked base point. -/

noncomputable section
open Set Topology

namespace Topo.ClassicalInputs
open MarkedSphere

theorem circleSection_continuousAt {z : Circle} (hz : z ≠ 1) :
    ContinuousAt circleSection z := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have he : e.symm z ≠ (0 : AddCircle (1 : ℝ)) := by
    intro h
    have h' := congrArg e h
    simp only [Homeomorph.apply_symm_apply, e, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_zero] at h'
    exact hz h'
  have h := (AddCircle.continuousAt_equivIco (1 : ℝ) 0 he).comp e.symm.continuous.continuousAt
  have hm : ∀ w : Circle,
      ((AddCircle.equivIco (1 : ℝ) 0 (e.symm w)) : ℝ) ∈ unitInterval := by
    intro w
    exact ⟨(AddCircle.equivIco (1 : ℝ) 0 (e.symm w)).2.1,
      by simpa using (AddCircle.equivIco (1 : ℝ) 0 (e.symm w)).2.2.le⟩
  exact (continuousAt_subtype_val.comp h).codRestrict hm

theorem circleSection_lt_one (z : Circle) : circleSection z < 1 := by
  change ((AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle one_ne_zero).symm z)) : ℝ) < 1
  simpa using (AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle one_ne_zero).symm z)).2.2

theorem circleSection_pos {z : Circle} (hz : z ≠ 1) : 0 < circleSection z := by
  apply lt_of_le_of_ne (by exact bot_le)
  intro h
  have h' : circleSection z = 0 := h.symm
  have hc := congrArg circleCut h'
  simp only [circleCut_section, circleCut_zero] at hc
  exact hz hc

theorem circleCut_eq_one (s : unitInterval) : circleCut s = 1 ↔ s = 0 ∨ s = 1 := by
  constructor
  · intro h
    by_cases hs : s = 1
    · exact Or.inr hs
    · left
      have h' := congrArg circleSection h
      simpa only [circleSection_cut hs, circleSection_one] using h'
  · rintro (rfl | rfl) <;> simp

theorem circleCut_symm (s : unitInterval) : circleCut (unitInterval.symm s) = (circleCut s)⁻¹ := by
  have he : ((1 - (s : ℝ) : ℝ) : AddCircle (1 : ℝ)) = -(s.1 : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
  simp only [circleCut, AddCircle.homeomorphCircle_apply, unitInterval.coe_symm_eq, he,
    AddCircle.toCircle_neg]

theorem circleSection_inv {z : Circle} (hz : z ≠ 1) :
    circleSection z⁻¹ = unitInterval.symm (circleSection z) := by
  have hs : unitInterval.symm (circleSection z) ≠ 1 := by
    intro h
    exact (ne_of_gt (circleSection_pos hz)) (unitInterval.symm_eq_one.mp h)
  calc
    circleSection z⁻¹ = circleSection (circleCut (unitInterval.symm (circleSection z))) := by
      rw [circleCut_symm, circleCut_section]
    _ = unitInterval.symm (circleSection z) := circleSection_cut hs

end Topo.ClassicalInputs

namespace Topo.MarkedSphere

def CircleWitness.reverse {Z : Set Space} (w : CircleWitness Z) : CircleWitness Z where
  base := w.base
  param z := w.param z⁻¹
  continuous := w.continuous.comp continuous_inv
  injective := w.injective.comp inv_injective
  image := by
    change Set.range (w.param ∘ (fun z : Circle ↦ z⁻¹)) = Z
    rw [Set.range_comp, inv_surjective.range_eq, Set.image_univ, w.image]
  based := by simpa using w.based
  avoids z hz := w.avoids _ (fun h ↦ hz (inv_eq_one.mp h))

end Topo.MarkedSphere
