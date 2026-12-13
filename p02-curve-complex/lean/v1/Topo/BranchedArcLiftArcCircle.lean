import Topo.BranchedArcLiftIntervalLift
import Topo.BranchedArcLiftPreimages

/-! Explicit circle parametrization of the full preimage of a non-loop arc. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

private theorem circle_norm (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z

/-- The real coordinate traverses the interval once on each semicircle. -/
def circleParameter (z : Circle) : unitInterval :=
  ⟨((z : ℂ).re + 1) / 2, by
    have h := Complex.abs_re_le_norm (z : ℂ)
    rw [Circle.norm_coe, abs_le] at h
    constructor <;> linarith [h.1, h.2]⟩

theorem circleParameter_continuous : Continuous circleParameter := by
  apply Continuous.subtype_mk
  fun_prop

private theorem circleParameter_endpoint {z : Circle} (hz : (z : ℂ).im = 0) :
    circleParameter z = 0 ∨ circleParameter z = 1 := by
  have hn := circle_norm z
  rw [hz] at hn
  have hr : (z : ℂ).re = -1 ∨ (z : ℂ).re = 1 := by
    have he : (z : ℂ).re ^ 2 = (1 : ℝ) ^ 2 := by nlinarith
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with h | h
    · exact Or.inr h
    · exact Or.inl h
  rcases hr with hr | hr
  · left; apply Subtype.ext; simp [circleParameter, hr]
  · right; apply Subtype.ext; simp [circleParameter, hr]

private theorem circleParameter_inv (z : Circle) : circleParameter z⁻¹ = circleParameter z := by
  apply Subtype.ext
  simp [circleParameter]

private theorem upper_parameter (t : unitInterval) :
    ∃ z : Circle, 0 ≤ (z : ℂ).im ∧ circleParameter z = t := by
  have hc : Continuous (fun z : Circle ↦ (circleParameter z : ℝ)) :=
    continuous_subtype_val.comp circleParameter_continuous
  have h := isPreconnected_univ.intermediate_value (mem_univ (-1 : Circle))
    (mem_univ (1 : Circle)) hc.continuousOn
  have ht : (t : ℝ) ∈ Set.Icc (circleParameter (-1 : Circle) : ℝ)
      (circleParameter (1 : Circle) : ℝ) := by
    simp [circleParameter]
  obtain ⟨z, _, hz⟩ := h ht
  by_cases hi : 0 ≤ (z : ℂ).im
  · exact ⟨z, hi, Subtype.ext hz⟩
  · refine ⟨z⁻¹, ?_, (circleParameter_inv z).trans (Subtype.ext hz)⟩
    simp only [Circle.coe_inv_eq_conj, Complex.conj_im]
    linarith

/-- The upper and lower halves use the two deck-related interval lifts. -/
def doubleParam (C : Cover) (f : C(unitInterval, GenusTwo.Space)) (z : Circle) :
    GenusTwo.Space :=
  if 0 ≤ (z : ℂ).im then f (circleParameter z) else C.deck (f (circleParameter z))

private theorem endpoint_fixed (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) {z : Circle} (hz : (z : ℂ).im = 0) :
    C.deck (f (circleParameter z)) = f (circleParameter z) := by
  apply (C.fixed_iff _).mpr
  rcases circleParameter_endpoint hz with h | h
  · exact ⟨a.first, by rw [h, hp, a.start]⟩
  · exact ⟨a.last, by rw [h, hp, a.finish]⟩

theorem doubleParam_continuous (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) : Continuous (doubleParam C f) := by
  apply continuous_if_le continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)
    (f.continuous.comp circleParameter_continuous).continuousOn
    (C.deck.continuous.comp (f.continuous.comp circleParameter_continuous)).continuousOn
  intro z hz
  exact (endpoint_fixed C a f hp hz.symm).symm

theorem doubleParam_over (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) (z : Circle) :
    C.p (doubleParam C f z) = a.param (circleParameter z) := by
  unfold doubleParam
  split_ifs <;> simp only [deck_over, hp]

private theorem doubleParam_inverse (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) (z : Circle) :
    doubleParam C f z⁻¹ = C.deck (doubleParam C f z) := by
  have him : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
    simp only [Circle.coe_inv_eq_conj, Complex.conj_im]
  unfold doubleParam
  rw [circleParameter_inv, him]
  by_cases hi : (z : ℂ).im = 0
  · simp only [hi, neg_zero, le_refl, ite_true, endpoint_fixed C a f hp hi]
  · by_cases hpos : 0 ≤ (z : ℂ).im
    · have hneg : ¬ 0 ≤ -(z : ℂ).im := by
        intro hh
        apply hi
        linarith
      simp only [hpos, hneg, ite_false, ite_true]
    · have hneg : 0 ≤ -(z : ℂ).im := by linarith
      simp only [hpos, hneg, ite_false, ite_true, C.deck_square]

theorem doubleParam_injective (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) : Function.Injective (doubleParam C f) := by
  intro z w he
  have hq : circleParameter z = circleParameter w := a.injective
    ((doubleParam_over C a f hp z).symm.trans
      ((congrArg C.p he).trans (doubleParam_over C a f hp w)))
  have hr : (z : ℂ).re = (w : ℂ).re := by
    have h := congrArg Subtype.val hq
    dsimp [circleParameter] at h
    linarith
  have hz := circle_norm z
  have hw := circle_norm w
  have hsame : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by
    rw [hr] at hz
    nlinarith
  have him : (z : ℂ).im = (w : ℂ).im := by
    by_cases hzi : 0 ≤ (z : ℂ).im <;> by_cases hwi : 0 ≤ (w : ℂ).im
    · nlinarith
    · have hfix : C.deck (f (circleParameter z)) = f (circleParameter z) := by
        simpa only [doubleParam, hzi, hwi, ite_true, ite_false, ← hq] using he.symm
      have hm := (C.fixed_iff _).mp hfix
      have hends : circleParameter z = 0 ∨ circleParameter z = 1 := by
        by_cases h0 : circleParameter z = 0
        · exact Or.inl h0
        by_cases h1 : circleParameter z = 1
        · exact Or.inr h1
        exact False.elim (a.avoids _ h0 h1 (by simpa only [hp] using hm))
      rcases hends with h0 | h1 <;>
        have h := congrArg Subtype.val ‹circleParameter z = _› <;>
        dsimp [circleParameter] at h <;> nlinarith
    · have hfix : C.deck (f (circleParameter z)) = f (circleParameter z) := by
        simpa only [doubleParam, hzi, hwi, ite_true, ite_false, ← hq] using he
      have hm := (C.fixed_iff _).mp hfix
      have hends : circleParameter z = 0 ∨ circleParameter z = 1 := by
        by_cases h0 : circleParameter z = 0
        · exact Or.inl h0
        by_cases h1 : circleParameter z = 1
        · exact Or.inr h1
        exact False.elim (a.avoids _ h0 h1 (by simpa only [hp] using hm))
      rcases hends with h0 | h1 <;>
        have h := congrArg Subtype.val ‹circleParameter z = _› <;>
        dsimp [circleParameter] at h <;> nlinarith
    · nlinarith
  exact Circle.coe_injective (Complex.ext hr him)

theorem doubleParam_range (C : Cover) {Z : Set MarkedSphere.Space}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a.param t) : Set.range (doubleParam C f) = C.p ⁻¹' Z := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact a.image.le ⟨circleParameter z, doubleParam_over C a f hp z |>.symm⟩
  · intro hx
    obtain ⟨t, ht⟩ := a.image.ge hx
    obtain ⟨z, hz, hzt⟩ := upper_parameter t
    have he : doubleParam C f z = f t := by simp only [doubleParam, hz, ite_true, hzt]
    rcases (C.fibers (f t) x).mp ((hp t).trans ht) with h | h
    · exact ⟨z, he.trans h.symm⟩
    · exact ⟨z⁻¹, (doubleParam_inverse C a f hp z).trans
        ((congrArg C.deck he).trans h.symm)⟩

/-- An actual embedded-circle witness for the FULL preimage, conditional
only on H's Cover data and the frozen unbranched HL. -/
theorem nonloop_preimage_circle (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.SegmentWitness Z) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Z)) := by
  obtain ⟨f, hp⟩ := interval_lift C hL ⟨a.param, a.continuous⟩ a.avoids a.first a.last
    a.start a.finish
  have : T2Space GenusTwo.Space := C.regular.1
  exact ⟨⟨doubleParam C f,
    (doubleParam_continuous C a f hp).isClosedEmbedding (doubleParam_injective C a f hp)
      |>.isEmbedding,
    doubleParam_range C a f hp⟩⟩

end Topo.GenusTwoPreimages
