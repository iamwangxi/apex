import Topo.TwistClassicalInputs

/-! The hypotheses of the general equivariant collar theorem are verified
for actual full arc preimages, using the existing interval lifts and square charts. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves TwistModel TwistClassical GenusTwoPreimages

theorem parameter_inverse (z : Circle) : circleParameter z⁻¹ = circleParameter z := by
  apply Subtype.ext
  simp [circleParameter]

theorem parameter_endpoint_of_real (z : Circle) (hz : (z : ℂ).im = 0) :
    circleParameter z = 0 ∨ circleParameter z = 1 := by
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
  rw [hz] at hnorm
  have hr : (z : ℂ).re = -1 ∨ (z : ℂ).re = 1 := by
    have he : (z : ℂ).re ^ 2 = (1 : ℝ) ^ 2 := by nlinarith
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).symm
  rcases hr with hr | hr
  · left; apply Subtype.ext; simp [circleParameter, hr]
  · right; apply Subtype.ext; simp [circleParameter, hr]

theorem doubleParam_reflects (C : Cover) {Z : Set Sphere}
    (a : MarkedSphere.SegmentWitness Z) (f : C(unitInterval, Space))
    (hp : ∀ t, C.p (f t) = a.param t) (z : Circle) :
    doubleParam C f z⁻¹ = C.deck (doubleParam C f z) := by
  have him : ((z⁻¹ : Circle) : ℂ).im = -(z : ℂ).im := by
    simp only [Circle.coe_inv_eq_conj, Complex.conj_im]
  unfold doubleParam
  rw [parameter_inverse, him]
  by_cases hi : (z : ℂ).im = 0
  · have hfix : C.deck (f (circleParameter z)) = f (circleParameter z) := by
      apply (C.fixed_iff _).mpr
      rcases parameter_endpoint_of_real z hi with h | h
      · exact ⟨a.first, by rw [h, hp, a.start]⟩
      · exact ⟨a.last, by rw [h, hp, a.finish]⟩
    simp only [hi, neg_zero, le_refl, ite_true, hfix]
  · by_cases hpos : 0 ≤ (z : ℂ).im
    · have hneg : ¬ 0 ≤ -(z : ℂ).im := by intro h; apply hi; linarith
      simp only [hpos, hneg, ite_false, ite_true]
    · have hneg : 0 ≤ -(z : ℂ).im := by linarith
      simp only [hpos, hneg, ite_false, ite_true, C.deck_square]

theorem reflecting_preimage_circle (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set Sphere} (a : MarkedSphere.SegmentWitness Z) :
    ∃ w : SurfaceCurves.CircleWitness (C.p ⁻¹' Z),
      ∀ z, w.param z⁻¹ = C.deck (w.param z) := by
  obtain ⟨f, hf⟩ := interval_lift C hL ⟨a.param, a.continuous⟩ a.avoids
    a.first a.last a.start a.finish
  have : T2Space Space := C.regular.1
  refine ⟨⟨doubleParam C f,
    (doubleParam_continuous C a f hf).isClosedEmbedding
      (doubleParam_injective C a f hf) |>.isEmbedding,
    doubleParam_range C a f hf⟩, doubleParam_reflects C a f hf⟩

theorem branch_local_halfTurn (C : Cover) (x : Space) (hx : C.deck x = x) :
    Nonempty (LocalHalfTurn C.deck x) := by
  obtain ⟨j, hj⟩ := (C.fixed_iff x).mp hx
  obtain ⟨w, hw, ⟨A⟩⟩ := C.ramified j
  have hwx : w = x := C.fiber_eq_at_branch ((C.fixed_iff x).mp hx) (hw.trans hj)
  subst w
  have hb : MarkedSphere.mark j ∈ MarkedSphere.marks := ⟨j, rfl⟩
  have hcoord (y : A.upstairs) : C.deck y.1 = A.liftCoordinate (-A.source y) := by
    have he : A.liftCoordinate (A.source y) = y.1 := by
      simp [BranchChart.liftCoordinate]
    rw [← he, A.deck_coordinate hb]
  have hm : Set.MapsTo C.deck A.upstairs A.upstairs := by
    intro y hy
    rw [hcoord ⟨y, hy⟩]
    exact (A.source.symm (-A.source ⟨y, hy⟩)).2
  refine ⟨⟨A.upstairs, A.open_upstairs, A.contains_w, A.source, A.center_source, hm, ?_⟩⟩
  intro y
  have he : (⟨C.deck y.1, hm y.2⟩ : A.upstairs) = A.source.symm (-A.source y) :=
    Subtype.ext (hcoord y)
  rw [he, Homeomorph.apply_symm_apply]

/-- Only the new GENERAL collar theorem is used here. The actual square
charts and reflected circle hypotheses have just been proved from Cover. -/
theorem symmetric_preimage_collar (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hE : EquivariantCollar) (a : MarkedSphere.Arc) (ha : ¬ a.Loop) :
    ∃ N : Collar (C.p ⁻¹' a.1), ∀ u, C.deck (N.param u) = N.param (flip u) := by
  obtain ⟨w⟩ := a.nonloop_iff_segment.mp ha
  obtain ⟨c, hc⟩ := reflecting_preimage_circle C hL w
  have : T2Space Space := C.regular.1
  have : ConnectedSpace Space := C.regular.2.1
  let : ChartedSpace ℂ Space := Classical.choice C.regular.2.2
  exact hE Space C.deck C.deck_square (C.p ⁻¹' a.1) c hc
    (fun x _ hx ↦ branch_local_halfTurn C x hx)

theorem symmetric_twist_commutes (C : Cover) [T2Space Space] (Z : Set Space) (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    ∀ x, N.globalTwist (C.deck x) = C.deck (N.globalTwist x) := by
  intro x
  by_cases hx : x ∈ Set.range N.param
  · obtain ⟨u, rfl⟩ := hx
    rw [hN, N.globalTwist_param, N.globalTwist_param, hN, twist_flip]
  · have hdx : C.deck x ∉ Set.range N.param := by
      rintro ⟨u, hu⟩
      have he : x = N.param (flip u) := by
        rw [← hN, hu, C.deck_square]
      exact hx ⟨flip u, he.symm⟩
    rw [N.globalTwist_outside _ hdx, N.globalTwist_outside _ hx]

end Topo.GenusTwoCoverInputs
