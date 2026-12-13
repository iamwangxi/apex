import Topo.SubsurfaceCurveGeometry

/-! Glue an embedded annulus to an embedded disk along their common end.
The resulting outer circle bounds an embedded disk. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge.AnnulusDisk
open SurfaceCurves

def plot (p : Circle × unitInterval) : GenusTwo.Disk :=
  ⟨(p.2 : ℝ) • (p.1 : ℂ), by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
    exact p.2.2.2⟩

theorem plot_continuous : Continuous plot := by
  unfold plot
  fun_prop

theorem plot_norm (p : Circle × unitInterval) : ‖(plot p).1‖ = p.2 := by
  simp [plot, norm_smul, abs_of_nonneg p.2.2.1]

theorem plot_surjective : Function.Surjective plot := by
  intro x
  by_cases hx : x.1 = 0
  · exact ⟨(1, 0), Subtype.ext (by simpa [plot] using hx.symm)⟩
  · let r : unitInterval := ⟨‖x.1‖, norm_nonneg _, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.2⟩
    exact ⟨(GenusTwoPreimages.unitDirection x.1 hx, r), Subtype.ext (by
      change (‖x.1‖ : ℝ) • ((‖x.1‖⁻¹ : ℝ) • x.1) = x.1
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul])⟩

theorem plot_eq_coordinates {p q : Circle × unitInterval} (h : plot p = plot q) :
    p.2 = q.2 ∧ (p.2 = 0 ∨ p.1 = q.1) := by
  have hr : p.2 = q.2 := Subtype.ext (by
    simpa only [plot_norm] using congrArg (fun x : GenusTwo.Disk ↦ ‖x.1‖) h)
  refine ⟨hr, ?_⟩
  by_cases hz : p.2 = 0
  · exact Or.inl hz
  · right
    apply Circle.coe_injective
    have hp : (p.2 : ℝ) ≠ 0 := fun he ↦ hz (Subtype.ext he)
    apply smul_right_injective ℂ hp
    simpa only [plot, hr] using congrArg Subtype.val h

def innerTime (r : unitInterval) : unitInterval :=
  ⟨min 1 (2 * (r : ℝ)), le_min (by norm_num) (mul_nonneg (by norm_num) r.2.1),
    min_le_left _ _⟩

def outerTime (r : unitInterval) : unitInterval :=
  ⟨min 1 (2 - 2 * (r : ℝ)), le_min (by norm_num) (by linarith [r.2.2]),
    min_le_left _ _⟩

theorem innerTime_continuous : Continuous innerTime := by unfold innerTime; fun_prop
theorem outerTime_continuous : Continuous outerTime := by unfold outerTime; fun_prop

universe u
variable {X : Type u} [TopologicalSpace X]

def pasted (f : Circle × unitInterval → X) (g : GenusTwo.Disk → X)
    (b : Circle → Circle) (p : Circle × unitInterval) : X :=
  if (p.2 : ℝ) ≤ 1 / 2 then g (plot (b p.1, innerTime p.2))
  else f (p.1, outerTime p.2)

theorem pasted_continuous (f : Circle × unitInterval → X) (hf : Continuous f)
    (g : GenusTwo.Disk → X) (hg : Continuous g) (b : Circle → Circle)
    (hb : Continuous b) (he : ∀ z, g (GenusTwo.boundaryPoint (b z)) = f (z, 1)) :
    Continuous (pasted f g b) := by
  apply Continuous.if_le
    (hg.comp (plot_continuous.comp
      ((hb.comp continuous_fst).prodMk (innerTime_continuous.comp continuous_snd))))
    (hf.comp (continuous_fst.prodMk (outerTime_continuous.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const
  intro p hp
  change (p.2 : ℝ) = 1 / 2 at hp
  have hi : innerTime p.2 = 1 := Subtype.ext (by simp [innerTime, hp])
  have ho : outerTime p.2 = 1 := Subtype.ext (by norm_num [outerTime, hp])
  change g (plot (b p.1, innerTime p.2)) = f (p.1, outerTime p.2)
  simpa [hi, ho, plot, GenusTwo.boundaryPoint] using he p.1

theorem pasted_fiber (f : Circle × unitInterval → X) (g : GenusTwo.Disk → X)
    (b : Circle → Circle) {p q : Circle × unitInterval} (h : plot p = plot q) :
    pasted f g b p = pasted f g b q := by
  obtain ⟨hr, hz | ha⟩ := plot_eq_coordinates h
  · simp [pasted, hz, ← hr, innerTime, plot]
  · have hpq : p = q := Prod.ext ha hr
    rw [hpq]

def glued (f : Circle × unitInterval → X) (g : GenusTwo.Disk → X)
    (b : Circle → Circle) (x : GenusTwo.Disk) : X :=
  pasted f g b (Classical.choose (plot_surjective x))

theorem glued_plot (f : Circle × unitInterval → X) (g : GenusTwo.Disk → X)
    (b : Circle → Circle) (p : Circle × unitInterval) :
    glued f g b (plot p) = pasted f g b p :=
  pasted_fiber f g b (Classical.choose_spec (plot_surjective (plot p)))

theorem glued_continuous (f : Circle × unitInterval → X) (hf : Continuous f)
    (g : GenusTwo.Disk → X) (hg : Continuous g) (b : Circle → Circle)
    (hb : Continuous b) (he : ∀ z, g (GenusTwo.boundaryPoint (b z)) = f (z, 1)) :
    Continuous (glued f g b) := by
  apply (IsQuotientMap.of_surjective_continuous plot_surjective
    plot_continuous).continuous_iff.mpr
  exact (pasted_continuous f hf g hg b hb he).congr (fun p ↦ (glued_plot f g b p).symm)

theorem pasted_injective_mod_plot (f : Circle × unitInterval → X)
    (hf : Function.Injective f) (g : GenusTwo.Disk → X) (hg : Function.Injective g)
    (b : Circle → Circle) (hb : Function.Injective b)
    (ha : ∀ z t, t ≠ 1 → f (z, t) ∉ Set.range g)
    {p q : Circle × unitInterval} (he : pasted f g b p = pasted f g b q) :
    plot p = plot q := by
  rcases p with ⟨z, r⟩
  rcases q with ⟨w, s⟩
  by_cases hr : (r : ℝ) ≤ 1 / 2 <;> by_cases hs : (s : ℝ) ≤ 1 / 2
  · simp only [pasted, hr, hs, if_true, if_false] at he
    obtain ⟨ht, hz | hz⟩ := plot_eq_coordinates (hg he)
    all_goals
      have ht' := congrArg (fun t : unitInterval ↦ (t : ℝ)) ht
      have hr2 : 2 * (r : ℝ) ≤ 1 := by linarith
      have hs2 : 2 * (s : ℝ) ≤ 1 := by linarith
      simp only [innerTime, min_eq_right hr2, min_eq_right hs2] at ht'
      have hrs : r = s := Subtype.ext (by linarith)
    · have hz' := congrArg (fun t : unitInterval ↦ (t : ℝ)) hz
      simp only [innerTime, min_eq_right hr2] at hz'
      change 2 * (r : ℝ) = 0 at hz'
      have hr0 : r = 0 := Subtype.ext (by change (r : ℝ) = 0; linarith)
      simp [plot, hr0, ← hrs]
    · have hzw : z = w := hb hz
      rw [hzw, hrs]
  · simp only [pasted, hr, hs, if_true, if_false] at he
    have ht : outerTime s ≠ 1 := by
      intro ht
      have ht' := congrArg (fun t : unitInterval ↦ (t : ℝ)) ht
      have hs2 : 2 - 2 * (s : ℝ) ≤ 1 := by linarith
      simp only [outerTime, min_eq_right hs2] at ht'
      change 2 - 2 * (s : ℝ) = 1 at ht'
      linarith
    exact (ha w (outerTime s) ht ⟨_, he⟩).elim
  · simp only [pasted, hr, hs, if_true, if_false] at he
    have ht : outerTime r ≠ 1 := by
      intro ht
      have ht' := congrArg (fun t : unitInterval ↦ (t : ℝ)) ht
      have hr2 : 2 - 2 * (r : ℝ) ≤ 1 := by linarith
      simp only [outerTime, min_eq_right hr2] at ht'
      change 2 - 2 * (r : ℝ) = 1 at ht'
      linarith
    exact (ha z (outerTime r) ht ⟨_, he.symm⟩).elim
  · simp only [pasted, hr, hs, if_true, if_false] at he
    have hp := hf he
    have hz := congrArg Prod.fst hp
    have ht := congrArg (fun p : Circle × unitInterval ↦ (p.2 : ℝ)) hp
    have hr2 : 2 - 2 * (r : ℝ) ≤ 1 := by linarith
    have hs2 : 2 - 2 * (s : ℝ) ≤ 1 := by linarith
    simp only [outerTime, min_eq_right hr2, min_eq_right hs2] at ht
    have hrs : r = s := Subtype.ext (by linarith)
    have hzw : z = w := hz
    rw [hzw, hrs]

theorem glued_injective (f : Circle × unitInterval → X) (hf : Function.Injective f)
    (g : GenusTwo.Disk → X) (hg : Function.Injective g)
    (b : Circle → Circle) (hb : Function.Injective b)
    (ha : ∀ z t, t ≠ 1 → f (z, t) ∉ Set.range g) :
    Function.Injective (glued f g b) := by
  intro x y he
  obtain ⟨p, rfl⟩ := plot_surjective x
  obtain ⟨q, rfl⟩ := plot_surjective y
  rw [glued_plot, glued_plot] at he
  exact pasted_injective_mod_plot f hf g hg b hb ha he

theorem glued_boundary (f : Circle × unitInterval → X) (g : GenusTwo.Disk → X)
    (b : Circle → Circle) :
    glued f g b '' GenusTwo.diskBoundary = Set.range (fun z ↦ f (z, 0)) := by
  have hp (z : Circle) : plot (z, 1) = GenusTwo.boundaryPoint z :=
    Subtype.ext (one_smul ℝ (z : ℂ))
  have hg (z : Circle) : glued f g b (GenusTwo.boundaryPoint z) = f (z, 0) := by
    rw [← hp, glued_plot]
    norm_num [pasted, outerTime]
  rw [← GenusTwoPreimages.disk_boundaryPoint_range, ← Set.range_comp]
  exact congrArg Set.range (funext hg)

/-- The annulus end is parametrized arbitrarily. The boundary coordinates
are factored through the given disk embedding, not silently identified. -/
theorem boundsDisk_outer [T2Space X] (f : Circle × unitInterval → X)
    (hf : IsEmbedding f) (g : GenusTwo.Disk → X) (hg : IsEmbedding g)
    (he : Set.range (fun z ↦ f (z, 1)) = g '' GenusTwo.diskBoundary)
    (ha : ∀ z t, t ≠ 1 → f (z, t) ∉ Set.range g) :
    BoundsDisk (Set.range (fun z ↦ f (z, 0))) := by
  let e : Circle → X := g ∘ GenusTwo.boundaryPoint
  have hei : IsEmbedding e := hg.comp
    (GenusTwoPreimages.disk_boundaryPoint_continuous.isClosedEmbedding
      GenusTwoPreimages.disk_boundaryPoint_injective).isEmbedding
  have her : Set.range e = g '' GenusTwo.diskBoundary := by
    rw [Set.range_comp, GenusTwoPreimages.disk_boundaryPoint_range]
  obtain ⟨b, hb, hbe⟩ := StandardSubsurfaceCurves.embedding_factor e hei
    (fun z ↦ f (z, 1)) (hf.comp (isEmbedding_prodMkLeft 1)) (by rw [her, he])
  refine ⟨glued f g b, (glued_continuous f hf.continuous g hg.continuous b
    hb.continuous hbe).isClosedEmbedding (glued_injective f hf.injective g hg.injective b
      hb.injective ha) |>.isEmbedding, glued_boundary f g b⟩

end Topo.CappedTorusBridge.AnnulusDisk
