import Topo.ArcSurgerySideRectSeam

/-! Positive-width rectangle bands along actual boundary intervals.
The two transverse ends remain genuine nonconstant arcs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Band
open ClassicalInputs Topo.PLBigonSurgery

def radius (ρ : ℝ) (d : unitInterval) : ℝ := 1 - ρ * (d : ℝ)

theorem radius_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : unitInterval) :
    0 < radius ρ d ∧ radius ρ d ≤ 1 := by
  unfold radius
  constructor <;> nlinarith [d.2.1, d.2.2]

def radialRectangle (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) : C(Rectangle, GenusTwo.Disk) :=
  ⟨fun p ↦ ⟨(radius ρ p.2 : ℂ) * ((η p.1 : Circle) : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_bounds hρ0 hρ1 p.2).1]
      exact (radius_bounds hρ0 hρ1 p.2).2⟩, by
    apply Continuous.subtype_mk
    have hη : Continuous (fun p : Rectangle ↦ ((η p.1 : Circle) : ℂ)) :=
      continuous_subtype_val.comp (η.continuous.comp continuous_fst)
    have hr : Continuous (fun p : Rectangle ↦ radius ρ p.2) := by unfold radius; fun_prop
    exact (Complex.continuous_ofReal.comp hr).mul hη⟩

theorem radialRectangle_norm {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) (p : Rectangle) :
    ‖(radialRectangle ρ hρ0 hρ1 η p).1‖ = radius ρ p.2 := by
  change ‖(radius ρ p.2 : ℂ) * _‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radius_bounds hρ0 hρ1 p.2).1]

theorem radialRectangle_injective {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {η : C(unitInterval, Circle)} (hη : Function.Injective η) :
    Function.Injective (radialRectangle ρ hρ.le hρ1 η) := by
  intro p q he
  have hn := congrArg (fun z : GenusTwo.Disk ↦ ‖z.1‖) he
  rw [radialRectangle_norm, radialRectangle_norm] at hn
  have hd : p.2 = q.2 := by
    apply Subtype.ext
    unfold radius at hn
    nlinarith
  have hv := congrArg Subtype.val he
  change (radius ρ p.2 : ℂ) * ((η p.1 : Circle) : ℂ) =
    (radius ρ q.2 : ℂ) * ((η q.1 : Circle) : ℂ) at hv
  rw [hd] at hv
  have hp : (radius ρ q.2 : ℂ) ≠ 0 := by exact_mod_cast (radius_bounds hρ.le hρ1 q.2).1.ne'
  have ht : p.1 = q.1 := hη (Subtype.ext (mul_left_cancel₀ hp hv))
  exact Prod.ext ht hd

theorem radialRectangle_base {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) (t : unitInterval) :
    radialRectangle ρ hρ0 hρ1 η (t, 0) = GenusTwo.boundaryPoint (η t) := by
  apply Subtype.ext
  simp [radialRectangle, radius, GenusTwo.boundaryPoint]

theorem radialRectangle_inside {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) {p : Rectangle} (hp : p.2 ≠ 0) :
    ‖(radialRectangle ρ hρ.le hρ1 η p).1‖ < 1 := by
  rw [radialRectangle_norm, radius]
  have hd : (0 : ℝ) < p.2 := unitInterval.pos_iff_ne_zero.mpr hp
  linarith [mul_pos hρ hd]

theorem radialRectangle_dist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) (p : Rectangle) :
    dist (radialRectangle ρ hρ0 hρ1 η p) (GenusTwo.boundaryPoint (η p.1)) ≤ ρ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(radius ρ p.2 : ℂ) * ((η p.1 : Circle) : ℂ) - ((η p.1 : Circle) : ℂ)‖ ≤ ρ
  have he : (radius ρ p.2 : ℂ) * ((η p.1 : Circle) : ℂ) - ((η p.1 : Circle) : ℂ) =
      ((radius ρ p.2 - 1 : ℝ) : ℂ) * ((η p.1 : Circle) : ℂ) := by push_cast; ring
  rw [he, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hr : radius ρ p.2 - 1 = -(ρ * (p.2 : ℝ)) := by unfold radius; ring
  rw [hr, abs_neg, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg p.2.2.1]
  exact mul_le_of_le_one_right hρ0 p.2.2.2

/-- A real positive-width band is supplied inside any tube of the full
boundary interval. Raw can only meet its base; every other band point
lies in the old-free part of the parent disk. -/
theorem exists_free_band {E R A O : Set Space} (P : DiskPatch E)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβE : Set.range β ⊆ frontier E) (hβR : Set.range β ⊆ R)
    (hO : IsOpen O) (hβO : Set.range β ⊆ O)
    (hRaw : (R ∩ E) ∩ O ⊆ frontier E) (hOld : Disjoint A (interior E ∩ O)) :
    ∃ f : C(Rectangle, Space), Function.Injective f ∧
      (∀ t, f (t, 0) = β t) ∧ Set.range f ⊆ E ∩ O ∧
      R ∩ Set.range f ⊆ f '' RectSeam.bottom ∧ Disjoint A (f '' RectSeam.offBottom) ∧
      R ∩ Set.range f = Set.range β := by
  let q := DiskArc.Patch.patchCoordinates P
  let H := bdryHomeo P
  let η : C(unitInterval, Circle) :=
    ⟨fun t ↦ H.symm ⟨β t, hβE (Set.mem_range_self t)⟩,
      H.symm.continuous.comp (β.continuous.subtype_mk _)⟩
  have hηβ : ∀ t, q.map (GenusTwo.boundaryPoint (η t)) = β t := by
    intro t
    exact congrArg Subtype.val (H.apply_symm_apply ⟨β t, hβE (Set.mem_range_self t)⟩)
  have hη : Function.Injective η := by
    intro s t he
    apply hβ
    rw [← hηβ s, ← hηβ t, he]
  let Jset : Set GenusTwo.Disk := Set.range (fun t ↦ GenusTwo.boundaryPoint (η t))
  have hJc : IsCompact Jset := isCompact_range
    (GenusTwoPreimages.disk_boundaryPoint_continuous.comp η.continuous)
  have hJO : Jset ⊆ q.map ⁻¹' O := by
    rintro z ⟨t, rfl⟩
    change q.map (GenusTwo.boundaryPoint (η t)) ∈ O
    rw [hηβ]
    exact hβO (Set.mem_range_self t)
  obtain ⟨ε, hε, hth⟩ := hJc.exists_thickening_subset_open (hO.preimage q.map.continuous) hJO
  let ρ : ℝ := min (1 / 2) (ε / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (by linarith)
  let f := q.map.comp (radialRectangle ρ hρ.le hρ1 η)
  have hfi : Function.Injective f := q.injective.comp (radialRectangle_injective hρ hρ1 hη)
  have hbase : ∀ t, f (t, 0) = β t := by
    intro t
    change q.map (radialRectangle ρ hρ.le hρ1 η (t, 0)) = _
    rw [radialRectangle_base, hηβ]
  have hFO : Set.range f ⊆ E ∩ O := by
    rintro y ⟨p, rfl⟩
    refine ⟨(q.equiv (radialRectangle ρ hρ.le hρ1 η p)).2, ?_⟩
    apply hth
    rw [Metric.mem_thickening_iff]
    exact ⟨GenusTwo.boundaryPoint (η p.1), Set.mem_range_self p.1,
      (radialRectangle_dist hρ.le hρ1 η p).trans_lt hρε⟩
  have hR : R ∩ Set.range f ⊆ f '' RectSeam.bottom := by
    rintro y ⟨hyR, hyF⟩
    have hyfront : y ∈ frontier E := hRaw ⟨⟨hyR, (hFO hyF).1⟩, (hFO hyF).2⟩
    obtain ⟨p, hp⟩ := hyF
    rw [← hp] at hyfront
    have hn : ‖(radialRectangle ρ hρ.le hρ1 η p).1‖ = 1 := (q.boundary _).mp hyfront
    rw [radialRectangle_norm, radius] at hn
    have hmul : ρ * (p.2 : ℝ) = 0 := by linarith
    have hd : p.2 = 0 := Subtype.ext ((mul_eq_zero.mp hmul).resolve_left hρ.ne')
    exact ⟨p, ⟨Set.mem_univ _, hd⟩, hp⟩
  have hA : Disjoint A (f '' RectSeam.offBottom) := by
    apply Set.disjoint_left.mpr
    rintro y hyA ⟨p, hp, hpy⟩
    have hi : f p ∈ interior E := (q.inside _).mpr (radialRectangle_inside hρ hρ1 η hp)
    have ho : f p ∈ O := (hFO (Set.mem_range_self p)).2
    exact Set.disjoint_left.mp hOld hyA (hpy ▸ ⟨hi, ho⟩)
  have hbottom : f '' RectSeam.bottom = Set.range β := by
    apply Set.Subset.antisymm
    · rintro y ⟨p, hp, hpy⟩
      have hd : p.2 = 0 := hp.2
      have he : f p = f (p.1, 0) := congrArg f (Prod.ext rfl hd)
      exact ⟨p.1, (hbase p.1).symm.trans (he.symm.trans hpy)⟩
    · rintro y ⟨t, ht⟩
      exact ⟨(t, 0), ⟨Set.mem_univ _, rfl⟩, (hbase t).trans ht⟩
  refine ⟨f, hfi, hbase, hFO, hR, hA, ?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact hbottom ▸ hR hy
  · intro y hy
    refine ⟨hβR hy, ?_⟩
    obtain ⟨t, ht⟩ := hy
    exact ⟨(t, 0), (hbase t).trans ht⟩

/-- The hypotheses of the seam construction are supplied by an existing
actual local old-free side, without any extra side-existence input. -/
theorem exists_band_of_side {R A : Set Space} {x : Space} (P : Global.SideAt R A x)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβP : Set.range β ⊆ R ∩ P.neighborhood) :
    ∃ f : C(Rectangle, Space), Function.Injective f ∧
      (∀ t, f (t, 0) = β t) ∧ Set.range f ⊆ P.disk ∩ P.neighborhood ∧
      R ∩ Set.range f ⊆ f '' RectSeam.bottom ∧ Disjoint A (f '' RectSeam.offBottom) ∧
      R ∩ Set.range f = Set.range β := by
  apply exists_free_band P.patch hβ (fun y hy ↦ P.boundary (hβP hy))
    (fun y hy ↦ (hβP hy).1) P.open_neighborhood (fun y hy ↦ (hβP hy).2)
  · rintro y ⟨⟨hyR, _⟩, hyU⟩
    exact P.boundary ⟨hyR, hyU⟩
  · exact P.avoids.mono_right Set.inter_subset_left

end Topo.MarkedSphere.ArcSurgeryTaskSide.Band
