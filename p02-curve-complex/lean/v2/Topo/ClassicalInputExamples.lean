import Topo.ClassicalInputs

/-! Kernel-checked sanity checks on actual sphere subsets. These do not assert
that all the classical propositions have been inhabited. -/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable
namespace Topo.ClassicalInputs
open MarkedSphere

def emptySystem : ArcSystem Empty where
  arc := Empty.elim
  vertices := ∅
  endpoints_mem e := Empty.elim e
  disjoint e := Empty.elim e

theorem emptySystem_tame :
    ∃ H : AmbientIsotopy marks, ∀ e, OctahedralPL (H.slice 1 '' (emptySystem.arc e).1) :=
  ⟨AmbientIsotopy.refl marks, fun e ↦ Empty.elim e⟩

def singleSystem (a : Arc) : ArcSystem Unit where
  arc _ := a
  vertices := a.ends
  endpoints_mem _ := Finset.Subset.refl _
  disjoint e f h := False.elim (h (Subsingleton.elim e f))

def quarterVector (t : unitInterval) : Three :=
  (1 - (t : ℝ)) • PiLp.single 2 0 1 + (t : ℝ) • PiLp.single 2 1 1

@[simp] theorem quarterVector_coord0 (t : unitInterval) : quarterVector t 0 = 1 - (t : ℝ) := by
  simp [quarterVector]

@[simp] theorem quarterVector_coord1 (t : unitInterval) : quarterVector t 1 = (t : ℝ) := by
  simp [quarterVector]

theorem quarterVector_nonzero (t : unitInterval) : quarterVector t ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Three ↦ x 0) h
  have h1 := congrArg (fun x : Three ↦ x 1) h
  change quarterVector t 0 = 0 at h0
  change quarterVector t 1 = 0 at h1
  rw [quarterVector_coord0] at h0
  rw [quarterVector_coord1] at h1
  linarith

def quarterParam (t : unitInterval) : Space :=
  ⟨‖quarterVector t‖⁻¹ • quarterVector t, by
    have hn := norm_ne_zero_iff.mpr (quarterVector_nonzero t)
    simp [norm_smul, inv_mul_cancel₀ hn]⟩

theorem quarterParam_continuous : Continuous quarterParam := by
  apply Continuous.subtype_mk
  have hv : Continuous quarterVector := by unfold quarterVector; fun_prop
  exact (hv.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (quarterVector_nonzero t)).smul hv

theorem quarterParam_injective : Function.Injective quarterParam := by
  intro t s h
  have hv := congrArg Subtype.val h
  have h0 := congrArg (fun x : Three ↦ x 0) hv
  have h1 := congrArg (fun x : Three ↦ x 1) hv
  change (‖quarterVector t‖⁻¹ • quarterVector t) 0 =
    (‖quarterVector s‖⁻¹ • quarterVector s) 0 at h0
  change (‖quarterVector t‖⁻¹ • quarterVector t) 1 =
    (‖quarterVector s‖⁻¹ • quarterVector s) 1 at h1
  simp only [PiLp.smul_apply, quarterVector_coord0, quarterVector_coord1,
    smul_eq_mul] at h0 h1
  have hn : ‖quarterVector t‖⁻¹ = ‖quarterVector s‖⁻¹ := by nlinarith [h0, h1]
  rw [← hn] at h1
  apply Subtype.ext
  exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (quarterVector_nonzero t))) h1

def quarterWitness : SegmentWitness (Set.range quarterParam) where
  first := 0
  last := 1
  distinct := by decide
  param := quarterParam
  continuous := quarterParam_continuous
  injective := quarterParam_injective
  image := rfl
  start := by
    apply Subtype.ext
    norm_num [quarterParam, quarterVector, mark, markVector, PiLp.norm_single]
  finish := by
    apply Subtype.ext
    norm_num [quarterParam, quarterVector, mark, markVector, PiLp.norm_single]
  avoids t h0 h1 := by
    have ht0 : 0 < (t : ℝ) := by
      have hn : (t : ℝ) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      exact lt_of_le_of_ne t.2.1 (Ne.symm hn)
    have ht1 : (t : ℝ) < 1 := by
      have hn : (t : ℝ) ≠ 1 := fun h ↦ h1 (Subtype.ext h)
      exact lt_of_le_of_ne t.2.2 hn
    have hn : 0 < ‖quarterVector t‖⁻¹ := inv_pos.mpr
      (norm_pos_iff.mpr (quarterVector_nonzero t))
    rintro ⟨i, hi⟩
    have hv := congrArg Subtype.val hi
    have hc0 := congrArg (fun x : Three ↦ x 0) hv
    have hc1 := congrArg (fun x : Three ↦ x 1) hv
    have hp0 : 0 < (quarterParam t).1 0 := by
      change 0 < ‖quarterVector t‖⁻¹ * quarterVector t 0
      rw [quarterVector_coord0]
      exact mul_pos hn (sub_pos.mpr ht1)
    have hp1 : 0 < (quarterParam t).1 1 := by
      change 0 < ‖quarterVector t‖⁻¹ * quarterVector t 1
      rw [quarterVector_coord1]
      exact mul_pos hn ht0
    fin_cases i <;>
      norm_num [mark, markVector, PiLp.single_apply] at hc0 hc1 <;> linarith

def quarterArc : Arc := ⟨Set.range quarterParam, Or.inl ⟨quarterWitness⟩⟩
def quarterSystem : ArcSystem Unit := singleSystem quarterArc

theorem quarter_ends : quarterArc.ends = {0, 1} := quarterWitness.endpoints

/-- The strengthened C4i homotopy premise has an actual sphere-arc witness. -/
theorem quarter_proper_homotopy :
    ProperSegmentHomotopy quarterWitness quarterWitness Set.univ :=
  ProperSegmentHomotopy.refl quarterWitness (Set.subset_univ _)

theorem quarter_homotopy : SegmentHomotopy quarterWitness quarterWitness Set.univ :=
  quarter_proper_homotopy.toSegmentHomotopy

/-- An interior parameter hitting its own first endpoint violates the new
condition, even though that mark is removed in the old ordinary condition. -/
theorem quarter_endpoint_crossing_excluded
    (h : C(unitInterval × unitInterval, Space))
    (he : h (mid, mid) = mark quarterWitness.first) : ¬ SegmentInteriorAvoidsMarks h := by
  apply SegmentInteriorAvoidsMarks.not_of_hits_mark (i := quarterWitness.first) ?_ ?_ he
  · intro hm
    have hv := congrArg (fun t : unitInterval ↦ (t : ℝ)) hm
    norm_num [mid] at hv
  · intro hm
    have hv := congrArg (fun t : unitInterval ↦ (t : ℝ)) hm
    norm_num [mid] at hv

/-- Exactly two endpoints cannot include the third mark in the review's disk. -/
theorem three_mark_disk_excluded {D : Set Space} (hr : mark 2 ∈ interior D) :
    ¬ TwoEndpointInteriorMarks D quarterWitness.first quarterWitness.last := by
  intro hD
  exact hD.no_third_mark (r := 2) (by decide) (by decide) hr

theorem quarter_isotopy : AmbientIsotopic marks quarterArc.1 quarterArc.1 :=
  AmbientIsotopic.refl _ _

theorem quarter_range_radial : Set.range quarterParam =
    radialSegment (PiLp.single 2 0 1) (PiLp.single 2 1 1) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change ‖quarterVector t‖ • (‖quarterVector t‖⁻¹ • quarterVector t) = quarterVector t
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (quarterVector_nonzero t)), one_smul]
  · rintro ⟨t, ht⟩
    change ‖quarterVector t‖ • x.1 = quarterVector t at ht
    have hx := congrArg (fun v : Three ↦ ‖quarterVector t‖⁻¹ • v) ht
    have hx' : x.1 = ‖quarterVector t‖⁻¹ • quarterVector t := by
      simpa only [smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (quarterVector_nonzero t)), one_smul] using hx
    exact ⟨t, Subtype.ext hx'.symm⟩

theorem quarter_PL : OctahedralPL quarterArc.1 := by
  refine ⟨1, fun _ ↦ PiLp.single 2 0 1, fun _ ↦ PiLp.single 2 1 1, ?_, ?_⟩
  · intro i
    refine ⟨?_, ?_, (fun _ ↦ 1), (fun _ ↦ Or.inl rfl), ?_, ?_⟩
    · norm_num [Fin.sum_univ_succ, PiLp.single_apply]
    · norm_num [Fin.sum_univ_succ, PiLp.single_apply]
    · intro j; fin_cases j <;> norm_num [PiLp.single_apply]
    · intro j; fin_cases j <;> norm_num [PiLp.single_apply]
  · simpa only [quarterArc, iUnion_const] using quarter_range_radial

/-- A nonempty, concrete instance of the tameness conclusion: this system
already is PL in the stipulated fixed triangulation. -/
theorem quarterSystem_tame : ∃ H : AmbientIsotopy marks,
    ∀ e, OctahedralPL (H.slice 1 '' (quarterSystem.arc e).1) := by
  refine ⟨AmbientIsotopy.refl marks, fun _ ↦ ?_⟩
  simpa only [AmbientIsotopy.refl, Homeomorph.refl_apply, Set.image_id,
    quarterSystem, singleSystem] using quarter_PL

end Topo.ClassicalInputs
