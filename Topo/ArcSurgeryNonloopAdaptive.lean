import Topo.ArcSurgeryNonloopRadialChart

/-! The adaptive push with its actual continuous radial profile exposed. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

def boundaryAngles {E : Set Space} (P : DiskPatch E) (a : ProperArc)
    (hfront : a.carrier ⊆ frontier E) : C(unitInterval, Circle) :=
  ⟨fun s ↦ (bdryHomeo P).symm ⟨a.param s, hfront (Set.mem_range_self s)⟩,
    (bdryHomeo P).symm.continuous.comp (a.param.continuous.subtype_mk _)⟩

theorem boundaryAngles_point {E : Set Space} (P : DiskPatch E) (a : ProperArc)
    (hfront : a.carrier ⊆ frontier E) (s : unitInterval) :
    (DiskArc.Patch.patchCoordinates P).map (GenusTwo.boundaryPoint
      (boundaryAngles P a hfront s)) = a.param s :=
  congrArg Subtype.val ((bdryHomeo P).apply_symm_apply
    ⟨a.param s, hfront (Set.mem_range_self s)⟩)

theorem boundaryAngles_injective {E : Set Space} (P : DiskPatch E) (a : ProperArc)
    (hne : a.first ≠ a.last) (hfront : a.carrier ⊆ frontier E) :
    Function.Injective (boundaryAngles P a hfront) := by
  intro s t he
  apply (a.segment hne).injective
  change a.param s = a.param t
  rw [← boundaryAngles_point P a hfront s, ← boundaryAngles_point P a hfront t, he]

theorem exists_adaptive_radial_push {D : Set Space} (P : DiskPatch D)
    (a : ProperArc) (hAD : a.carrier ⊆ frontier D) {S : Set Space}
    (hS : IsClosed S) (hmS : marks ⊆ S) (haS : Disjoint (a.carrier \ marks) S) :
    ∃ b : ProperArc, Nonempty (ProperHomotopy a b) ∧
      (b.carrier \ marks) ⊆ interior D ∧ Disjoint (b.carrier \ marks) S ∧
      ∃ (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2),
        (∀ s, s ≠ 0 → s ≠ 1 → 0 < δ s) ∧
        b.param = radialGraph P (boundaryAngles P a hAD) δ hδ0
          (fun s ↦ (hδh s).trans_lt (by norm_num)) := by
  let q := DiskArc.Patch.patchCoordinates P
  let η := boundaryAngles P a hAD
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
    avoids s t hs0 hs1 := fun hm ↦ hFsafe s t hs0 hs1 (hmS hm) }⟩, ?_, ?_, ?_⟩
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
  · let d : C(unitInterval, ℝ) := ⟨δ, obstacleWidth_continuous E η⟩
    refine ⟨d, hδ0, fun s ↦ (obstacleWidth_bounds E η s).2.1, hδpos, ?_⟩
    apply ContinuousMap.ext
    intro s
    change q.map (radialPoint (η s) (((1 : unitInterval) : ℝ) * δ s)
      (hscaled s 1).1 (hscaled s 1).2.2) =
      q.map (radialPoint (η s) (δ s) (hδ0 s) (hδ1 s))
    simp only [Set.Icc.coe_one, one_mul]

end Topo.MarkedSphere.HatcherSurgery.Nonloop
