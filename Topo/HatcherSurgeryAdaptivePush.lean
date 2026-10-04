import Topo.HatcherSurgeryBoundaryPush

/-! A variable-width boundary push avoiding a closed obstacle set. Width
tends to zero at shared marked endpoints and is controlled by actual disk
distance to the obstacles, rather than by an unproved uniform endpoint gap. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

def radialPoint (z : Circle) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) : GenusTwo.Disk :=
  ⟨((1 - d : ℝ) : ℂ) * (z : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hd1), Circle.norm_coe, mul_one]
    linarith⟩

theorem radialPoint_norm (z : Circle) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ‖(radialPoint z d hd0 hd1).1‖ = 1 - d := by
  change ‖((1 - d : ℝ) : ℂ) * (z : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hd1),
    Circle.norm_coe, mul_one]

theorem radialPoint_zero (z : Circle) :
    radialPoint z 0 (by norm_num) (by norm_num) = GenusTwo.boundaryPoint z := by
  apply Subtype.ext
  simp [radialPoint, GenusTwo.boundaryPoint]

theorem radialPoint_dist (z : Circle) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    dist (radialPoint z d hd0 hd1) (GenusTwo.boundaryPoint z) = d := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖((1 - d : ℝ) : ℂ) * (z : ℂ) - (z : ℂ)‖ = d
  have he : ((1 - d : ℝ) : ℂ) * (z : ℂ) - (z : ℂ) = (-d : ℂ) * (z : ℂ) := by push_cast; ring
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hd0, Circle.norm_coe, mul_one]

theorem radialPoint_simple (η : C(unitInterval, Circle)) (d : unitInterval → ℝ)
    (hd0 : ∀ s, 0 ≤ d s) (hd1 : ∀ s, d s < 1)
    (hη : ∀ s t, η s = η t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∀ s t, radialPoint (η s) (d s) (hd0 s) (hd1 s) =
      radialPoint (η t) (d t) (hd0 t) (hd1 t) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro s t he
  have hn := congrArg (fun z : GenusTwo.Disk ↦ ‖z.1‖) he
  rw [radialPoint_norm, radialPoint_norm] at hn
  have hd : d s = d t := by linarith
  have hc := congrArg Subtype.val he
  change ((1 - d s : ℝ) : ℂ) * (η s : ℂ) = ((1 - d t : ℝ) : ℂ) * (η t : ℂ) at hc
  rw [hd] at hc
  have hp : ((1 - d t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr (hd1 t)).ne'
  exact hη s t (Subtype.ext (mul_left_cancel₀ hp hc))

def endpointBump (s : unitInterval) : ℝ := 4 * (s : ℝ) * (1 - (s : ℝ))

theorem endpointBump_bounds (s : unitInterval) :
    0 ≤ endpointBump s ∧ endpointBump s ≤ 1 := hat_aux s

theorem endpointBump_pos (s : unitInterval) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    0 < endpointBump s := by
  have h0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm
    (fun he ↦ hs0 (Subtype.ext he)))
  have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he ↦ hs1 (Subtype.ext he))
  unfold endpointBump
  positivity

def obstacleWidth (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle)) (s : unitInterval) : ℝ :=
  min (1 / 2) (Metric.infDist (GenusTwo.boundaryPoint (η s)) E / 2) * endpointBump s

theorem obstacleWidth_continuous (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle)) :
    Continuous (obstacleWidth E η) := by
  have hd := (Metric.continuous_infDist_pt E).comp
    (GenusTwoPreimages.disk_boundaryPoint_continuous.comp η.continuous)
  unfold obstacleWidth endpointBump
  exact (continuous_const.min (hd.div_const 2)).mul (by fun_prop)

theorem obstacleWidth_bounds (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle))
    (s : unitInterval) : 0 ≤ obstacleWidth E η s ∧ obstacleWidth E η s ≤ 1 / 2 ∧
      obstacleWidth E η s ≤ Metric.infDist (GenusTwo.boundaryPoint (η s)) E / 2 := by
  let m := min (1 / 2) (Metric.infDist (GenusTwo.boundaryPoint (η s)) E / 2)
  have hm : 0 ≤ m := le_min (by norm_num) (div_nonneg Metric.infDist_nonneg (by norm_num))
  have hb := endpointBump_bounds s
  have hle : m * endpointBump s ≤ m := by nlinarith
  exact ⟨mul_nonneg hm hb.1, hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩

theorem obstacleWidth_pos (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle))
    (s : unitInterval) (hd : 0 < Metric.infDist (GenusTwo.boundaryPoint (η s)) E)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) : 0 < obstacleWidth E η s :=
  mul_pos (lt_min (by norm_num) (div_pos hd (by norm_num))) (endpointBump_pos s hs0 hs1)

theorem obstacleWidth_zero (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle)) :
    obstacleWidth E η 0 = 0 := by simp [obstacleWidth, endpointBump]

theorem obstacleWidth_one (E : Set GenusTwo.Disk) (η : C(unitInterval, Circle)) :
    obstacleWidth E η 1 = 0 := by simp [obstacleWidth, endpointBump]

/-- All shared marked endpoints are allowed in S. Its closedness is the
only obstacle regularity required; finite spectator unions satisfy it. -/
theorem exists_adaptive_boundary_push {D : Set Space} (P : DiskPatch D)
    (a : ProperArc) (hAD : a.carrier ⊆ frontier D) {S : Set Space}
    (hS : IsClosed S) (hmS : marks ⊆ S) (haS : Disjoint (a.carrier \ marks) S) :
    ∃ b : ProperArc, Nonempty (ProperHomotopy a b) ∧
      (b.carrier \ marks) ⊆ interior D ∧ Disjoint (b.carrier \ marks) S := by
  let q := DiskArc.Patch.patchCoordinates P
  let η : C(unitInterval, Circle) :=
    ⟨fun s ↦ (bdryHomeo P).symm ⟨a.param s, hAD (Set.mem_range_self s)⟩,
      (bdryHomeo P).symm.continuous.comp (a.param.continuous.subtype_mk
        (fun s ↦ hAD (Set.mem_range_self s)))⟩
  have hη : ∀ s, q.map (GenusTwo.boundaryPoint (η s)) = a.param s := by
    intro s
    exact congrArg Subtype.val ((bdryHomeo P).apply_symm_apply
      ⟨a.param s, hAD (Set.mem_range_self s)⟩)
  have hηsimple : ∀ s t, η s = η t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t he
    apply a.simple
    rw [← hη s, ← hη t, he]
  let E : Set GenusTwo.Disk := q.map ⁻¹' S
  have hE : IsClosed E := hS.preimage q.map.continuous
  have hEn : E.Nonempty := ⟨GenusTwo.boundaryPoint (η 0), by
    change q.map (GenusTwo.boundaryPoint (η 0)) ∈ S
    rw [hη, a.start]
    exact hmS (Set.mem_range_self _)⟩
  have hd : ∀ s, s ≠ 0 → s ≠ 1 → 0 < Metric.infDist
      (GenusTwo.boundaryPoint (η s)) E := by
    intro s hs0 hs1
    apply (hE.notMem_iff_infDist_pos hEn).mp
    intro hs
    apply Set.disjoint_left.mp haS ⟨Set.mem_range_self s, a.avoids s hs0 hs1⟩
    change q.map (GenusTwo.boundaryPoint (η s)) ∈ S at hs
    rwa [hη] at hs
  let δ := obstacleWidth E η
  have hδ0 : ∀ s, 0 ≤ δ s := fun s ↦ (obstacleWidth_bounds E η s).1
  have hδ1 : ∀ s, δ s < 1 := fun s ↦
    (obstacleWidth_bounds E η s).2.1.trans_lt (by norm_num)
  have hδpos : ∀ s, s ≠ 0 → s ≠ 1 → 0 < δ s :=
    fun s hs0 hs1 ↦ obstacleWidth_pos E η s (hd s hs0 hs1) hs0 hs1
  have hscaled : ∀ s t : unitInterval, 0 ≤ (t : ℝ) * δ s ∧
      (t : ℝ) * δ s ≤ δ s ∧ (t : ℝ) * δ s < 1 :=
    fun s t ↦ scale_profile_bounds (δ s) (hδ0 s) (hδ1 s) t
  let K : C(unitInterval × unitInterval, GenusTwo.Disk) :=
    ⟨fun st ↦ radialPoint (η st.1) ((st.2 : ℝ) * δ st.1) (hscaled st.1 st.2).1
      (hscaled st.1 st.2).2.2, by
      apply Continuous.subtype_mk
      change Continuous (fun st : unitInterval × unitInterval ↦
        ((1 - (st.2 : ℝ) * δ st.1 : ℝ) : ℂ) * (η st.1 : ℂ))
      have hδc := obstacleWidth_continuous E η
      have hcη : Continuous (fun st : unitInterval × unitInterval ↦ (η st.1 : ℂ)) :=
        continuous_subtype_val.comp (η.continuous.comp continuous_fst)
      exact (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd |>.mul
          (hδc.comp continuous_fst)))).mul hcη⟩
  let F : C(unitInterval × unitInterval, Space) := q.map.comp K
  have hF0 : ∀ s, F (s, 0) = a.param s := by
    intro s
    change q.map (radialPoint (η s) (((0 : unitInterval) : ℝ) * δ s)
      (hscaled s 0).1 (hscaled s 0).2.2) = _
    simpa only [Set.Icc.coe_zero, zero_mul, radialPoint_zero] using hη s
  have hFs0 : ∀ t, F (0, t) = mark a.first := by
    intro t
    change q.map (radialPoint (η 0) ((t : ℝ) * δ 0) (hscaled 0 t).1
      (hscaled 0 t).2.2) = _
    simp only [δ, obstacleWidth_zero, mul_zero, radialPoint_zero, hη, a.start]
  have hFs1 : ∀ t, F (1, t) = mark a.last := by
    intro t
    change q.map (radialPoint (η 1) ((t : ℝ) * δ 1) (hscaled 1 t).1
      (hscaled 1 t).2.2) = _
    simp only [δ, obstacleWidth_one, mul_zero, radialPoint_zero, hη, a.finish]
  have hFsafe : ∀ s t, s ≠ 0 → s ≠ 1 → F (s, t) ∉ S := by
    intro s t hs0 hs1 hs
    have hsE : K (s, t) ∈ E := hs
    have hle := Metric.infDist_le_dist_of_mem (x := GenusTwo.boundaryPoint (η s)) hsE
    rw [dist_comm] at hle
    change Metric.infDist (GenusTwo.boundaryPoint (η s)) E ≤
      dist (radialPoint (η s) ((t : ℝ) * δ s) (hscaled s t).1
        (hscaled s t).2.2) (GenusTwo.boundaryPoint (η s)) at hle
    rw [radialPoint_dist] at hle
    have hbound := (hscaled s t).2.1.trans (obstacleWidth_bounds E η s).2.2
    linarith [hd s hs0 hs1]
  have hFint : ∀ s t, s ≠ 0 → s ≠ 1 → t ≠ 0 → F (s, t) ∈ interior D := by
    intro s t hs0 hs1 ht0
    apply (q.inside _).mpr
    change ‖(radialPoint (η s) ((t : ℝ) * δ s) (hscaled s t).1
      (hscaled s t).2.2).1‖ < 1
    rw [radialPoint_norm]
    have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm
      (fun he ↦ ht0 (Subtype.ext he)))
    linarith [mul_pos ht (hδpos s hs0 hs1)]
  let b : ProperArc := {
    first := a.first
    last := a.last
    param := ⟨fun s ↦ F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    start := hFs0 1
    finish := hFs1 1
    avoids s hs0 hs1 := fun hm ↦ hFsafe s 1 hs0 hs1 (hmS hm)
    simple s t he := by
      apply radialPoint_simple η (fun u ↦ ((1 : unitInterval) : ℝ) * δ u)
        (fun u ↦ (hscaled u 1).1) (fun u ↦ (hscaled u 1).2.2) hηsimple s t
      apply q.injective
      exact he }
  refine ⟨b, ⟨{
    first_eq := rfl
    last_eq := rfl
    map := F
    source := hF0
    target := fun _ ↦ rfl
    start := hFs0
    finish := hFs1
    avoids s t hs0 hs1 := fun hm ↦ hFsafe s t hs0 hs1 (hmS hm) }⟩, ?_, ?_⟩
  · rintro x ⟨⟨s, rfl⟩, hm⟩
    have hs0 : s ≠ 0 := by
      intro he
      exact hm (by rw [he, b.start]; exact Set.mem_range_self _)
    have hs1 : s ≠ 1 := by
      intro he
      exact hm (by rw [he, b.finish]; exact Set.mem_range_self _)
    exact hFint s 1 hs0 hs1 (by norm_num)
  · apply Set.disjoint_left.mpr
    rintro x ⟨⟨s, rfl⟩, hm⟩ hx
    have hs0 : s ≠ 0 := by
      intro he
      exact hm (by rw [he, b.start]; exact Set.mem_range_self _)
    have hs1 : s ≠ 1 := by
      intro he
      exact hm (by rw [he, b.finish]; exact Set.mem_range_self _)
    exact hFsafe s 1 hs0 hs1 hx

end Topo.MarkedSphere.HatcherSurgery
