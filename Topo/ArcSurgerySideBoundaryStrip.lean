import Topo.ArcSurgeryTaskSideGlobal
import Topo.PLBigonSurgeryParallel

/-! An actual arbitrarily thin disk along a prescribed boundary interval.
The other boundary arc is supplied by the proved PLBigonSurgery complementary-arc tool. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.BoundaryStrip
open ClassicalInputs HatcherSurgery Topo.PLBigonSurgery

def axisParameter (z : GenusTwo.Disk) : unitInterval :=
  ⟨(z.1.re + 1) / 2, by
    have h := (Complex.abs_re_le_norm z.1).trans (mem_closedBall_zero_iff.mp z.2)
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]⟩

theorem axisParameter_continuous : Continuous axisParameter := by
  apply Continuous.subtype_mk
  fun_prop

theorem axisParameter_axis (t : unitInterval) : axisParameter (Axes.fullRealAxis t) = t := by
  apply Subtype.ext
  change ((Axes.fullRealAxis t).1.re + 1) / 2 = (t : ℝ)
  rw [Axes.fullRealAxis_re]
  ring

def radius (ρ : ℝ) (z : GenusTwo.Disk) : ℝ := 1 - ρ * z.1.im ^ 2

theorem radius_bounds {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (z : GenusTwo.Disk) :
    0 < radius ρ z ∧ radius ρ z ≤ 1 := by
  have hn := HalfWindow.norm_sq_coordinates z.1
  have hz := mem_closedBall_zero_iff.mp z.2
  have hy : z.1.im ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1, sq_nonneg z.1.re]
  constructor <;> unfold radius <;> nlinarith [sq_nonneg z.1.im]

def stripDisk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (η : C(unitInterval, Circle)) :
    C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun w ↦ ⟨((radius ρ (HalfWindow.foldDisk w) : ℝ) : ℂ) *
      ((η (axisParameter (HalfWindow.foldDisk w)) : Circle) : ℂ), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radius_bounds hρ0 hρ1 _).1]
      exact (radius_bounds hρ0 hρ1 _).2⟩, by
    apply Continuous.subtype_mk
    have hη : Continuous (fun w ↦ ((η (axisParameter (HalfWindow.foldDisk w)) : Circle) : ℂ)) :=
      continuous_subtype_val.comp (η.continuous.comp
        (axisParameter_continuous.comp HalfWindow.foldDisk.continuous))
    have hr : Continuous (fun w ↦ radius ρ (HalfWindow.foldDisk w)) := by
      unfold radius
      exact continuous_const.sub (continuous_const.mul
        ((Complex.continuous_im.comp
          (continuous_subtype_val.comp HalfWindow.foldDisk.continuous)).pow 2))
    exact (Complex.continuous_ofReal.comp hr).mul hη⟩

theorem stripDisk_norm {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) (w : GenusTwo.Disk) :
    ‖(stripDisk ρ hρ0 hρ1 η w).1‖ = radius ρ (HalfWindow.foldDisk w) := by
  change ‖((radius ρ (HalfWindow.foldDisk w) : ℝ) : ℂ) * _‖ = _
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radius_bounds hρ0 hρ1 _).1]

theorem stripDisk_injective {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    {η : C(unitInterval, Circle)} (hη : Function.Injective η) :
    Function.Injective (stripDisk ρ hρ.le hρ1 η) := by
  intro w v he
  let z := HalfWindow.foldDisk w
  let u := HalfWindow.foldDisk v
  have hn := congrArg (fun a : GenusTwo.Disk ↦ ‖a.1‖) he
  rw [stripDisk_norm, stripDisk_norm] at hn
  change radius ρ z = radius ρ u at hn
  have hp : (radius ρ u : ℂ) ≠ 0 := by exact_mod_cast (radius_bounds hρ.le hρ1 u).1.ne'
  have hv := congrArg Subtype.val he
  change (radius ρ z : ℂ) * ((η (axisParameter z) : Circle) : ℂ) =
    (radius ρ u : ℂ) * ((η (axisParameter u) : Circle) : ℂ) at hv
  rw [hn] at hv
  have ht := hη (Subtype.ext (mul_left_cancel₀ hp hv))
  have hx : z.1.re = u.1.re := by
    have h := congrArg Subtype.val ht
    change (z.1.re + 1) / 2 = (u.1.re + 1) / 2 at h
    linarith
  have hzY : 0 ≤ z.1.im := (HalfWindow.fold_bounds w).2
  have huY : 0 ≤ u.1.im := (HalfWindow.fold_bounds v).2
  have hy : z.1.im = u.1.im := by
    unfold radius at hn
    have hy2 : z.1.im ^ 2 = u.1.im ^ 2 := mul_left_cancel₀ hρ.ne' (by linarith [hn])
    exact (sq_eq_sq₀ hzY huY).mp hy2
  apply HalfWindow.foldDisk_injective
  exact Subtype.ext (Complex.ext hx hy)

theorem stripDisk_inside {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) {w : GenusTwo.Disk} (hw : w ∈ SurfaceCurves.diskInterior) :
    ‖(stripDisk ρ hρ.le hρ1 η w).1‖ < 1 := by
  have hy := ((HalfWindow.foldDisk_inside_iff w).mp hw).2
  rw [stripDisk_norm, radius]
  have hp : 0 < ρ * (HalfWindow.foldDisk w).1.im ^ 2 := mul_pos hρ (sq_pos_of_pos hy)
  linarith

theorem stripDisk_dist {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) (w : GenusTwo.Disk) :
    dist (stripDisk ρ hρ0 hρ1 η w)
      (GenusTwo.boundaryPoint (η (axisParameter (HalfWindow.foldDisk w)))) ≤ ρ := by
  let z := HalfWindow.foldDisk w
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖((radius ρ z : ℝ) : ℂ) * ((η (axisParameter z) : Circle) : ℂ) -
    ((η (axisParameter z) : Circle) : ℂ)‖ ≤ ρ
  have he : ((radius ρ z : ℝ) : ℂ) * ((η (axisParameter z) : Circle) : ℂ) -
      ((η (axisParameter z) : Circle) : ℂ) =
      ((radius ρ z - 1 : ℝ) : ℂ) * ((η (axisParameter z) : Circle) : ℂ) := by push_cast; ring
  rw [he, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hn := HalfWindow.norm_sq_coordinates z.1
  have hz := mem_closedBall_zero_iff.mp z.2
  have hy2 : z.1.im ^ 2 ≤ 1 := by nlinarith [norm_nonneg z.1, sq_nonneg z.1.re]
  have hmul : ρ * z.1.im ^ 2 ≤ ρ := mul_le_of_le_one_right hρ0 hy2
  unfold radius
  rw [abs_le]
  constructor <;> linarith [mul_nonneg hρ0 (sq_nonneg z.1.im)]

/-- An actual thin panel along the complete given boundary interval.
All points of its complementary edge except the endpoints lie inside the
original disk, so any old-interior avoidance is preserved. -/
theorem exists_panel (hJ : JordanSchoenflies) {E : Set Space} (P : DiskPatch E)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβE : Set.range β ⊆ frontier E) {O : Set Space} (hO : IsOpen O)
    (hβO : Set.range β ⊆ O) :
    ∃ K : Set Space, ∃ _PK : DiskPatch K, ∃ μ : C(unitInterval, Space),
      K ⊆ E ∧ K ⊆ O ∧ interior K ⊆ interior E ∧ Set.range β ⊆ frontier K ∧
      K ∩ frontier E = Set.range β ∧
      Function.Injective μ ∧ μ 0 = β 0 ∧ μ 1 = β 1 ∧
      Set.range β ∩ Set.range μ = {β 0, β 1} ∧ frontier K = Set.range β ∪ Set.range μ ∧
      Set.range μ \ {β 0, β 1} ⊆ interior E := by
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
  let f := q.map.comp (stripDisk ρ hρ.le hρ1 η)
  have hfi : Function.Injective f := q.injective.comp (stripDisk_injective hρ hρ1 hη)
  obtain ⟨⟨PK⟩, hKi, _⟩ := diskPatch_of_embedding hJ f hfi
  have hKE : Set.range f ⊆ E := by
    rintro y ⟨z, rfl⟩
    exact (q.equiv (stripDisk ρ hρ.le hρ1 η z)).2
  have hKO : Set.range f ⊆ O := by
    rintro y ⟨z, rfl⟩
    apply hth
    rw [Metric.mem_thickening_iff]
    exact ⟨GenusTwo.boundaryPoint (η (axisParameter (HalfWindow.foldDisk z))),
      Set.mem_range_self _, (stripDisk_dist hρ.le hρ1 η z).trans_lt hρε⟩
  have hKI : interior (Set.range f) ⊆ interior E := by
    rw [hKi]
    rintro y ⟨z, hz, rfl⟩
    exact (q.inside _).mpr (stripDisk_inside hρ hρ1 η hz)
  have hβK : Set.range β ⊆ Set.range f := by
    rintro y ⟨t, rfl⟩
    have ht : Axes.fullRealAxis t ∈ Set.range HalfWindow.foldDisk := by
      rw [HalfWindow.foldDisk_range]
      simp
    obtain ⟨w, hw⟩ := ht
    refine ⟨w, ?_⟩
    change q.map (stripDisk ρ hρ.le hρ1 η w) = β t
    have hs : stripDisk ρ hρ.le hρ1 η w = GenusTwo.boundaryPoint (η t) := by
      apply Subtype.ext
      change ((radius ρ (HalfWindow.foldDisk w) : ℝ) : ℂ) * _ = _
      rw [hw, axisParameter_axis]
      simp [radius, GenusTwo.boundaryPoint]
    rw [hs, hηβ]
  have hβfr : Set.range β ⊆ frontier (Set.range f) := by
    intro y hy
    rw [PK.closed.frontier_eq]
    exact ⟨hβK hy, fun hi ↦ (hβE hy).2 (hKI hi)⟩
  have hfrE : Set.range f ∩ frontier E ⊆ Set.range β := by
    rintro y ⟨⟨w, rfl⟩, hy⟩
    have hn : ‖(stripDisk ρ hρ.le hρ1 η w).1‖ = 1 := (q.boundary _).mp hy
    rw [stripDisk_norm, radius] at hn
    have him : (HalfWindow.foldDisk w).1.im = 0 := by
      have he : ρ * (HalfWindow.foldDisk w).1.im ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hρ.ne')
    refine ⟨axisParameter (HalfWindow.foldDisk w), ?_⟩
    change β (axisParameter (HalfWindow.foldDisk w)) = q.map (stripDisk ρ hρ.le hρ1 η w)
    rw [← hηβ]
    congr 1
    apply Subtype.ext
    change _ = ((radius ρ (HalfWindow.foldDisk w) : ℝ) : ℂ) * _
    simp [radius, him, GenusTwo.boundaryPoint]
  obtain ⟨μ, hμ, hμ0, hμ1, hmeet, hfront⟩ := exists_complementary_arc PK hβ hβfr
  have hmeetE : Set.range f ∩ frontier E = Set.range β := by
    apply Set.Subset.antisymm hfrE
    intro y hy
    exact ⟨hβK hy, hβE hy⟩
  refine ⟨Set.range f, PK, μ, hKE, hKO, hKI, hβfr, hmeetE,
    hμ, hμ0, hμ1, hmeet, hfront, ?_⟩
  rintro y ⟨hyμ, hnends⟩
  have hyK : y ∈ Set.range f := PK.closed.frontier_subset (by rw [hfront]; exact Or.inr hyμ)
  have hyE := hKE hyK
  rw [mem_interior_iff_notMem_frontier hyE]
  intro hyfr
  exact hnends (hmeet ▸ (show y ∈ Set.range β ∩ Set.range μ from ⟨hfrE ⟨hyK, hyfr⟩, hyμ⟩))

end Topo.MarkedSphere.ArcSurgeryTaskSide.BoundaryStrip
