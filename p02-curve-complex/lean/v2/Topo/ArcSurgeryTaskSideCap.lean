import Topo.ArcSurgeryTaskSideQuarter

/-! Small boundary caps of an exhibited disk, preserving its local boundary.
The cap is constructed in disk coordinates and shrunk by the tube lemma. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Cap
open ClassicalInputs HatcherSurgery Topo.PLBigonSurgery

def capComplex (η : unitInterval) (z : ℂ) : ℂ :=
  (1 - (η : ℝ) * z.im) • (⟨Real.sqrt (1 - ((η : ℝ) * z.re) ^ 2), (η : ℝ) * z.re⟩ : ℂ)

theorem capComplex_continuous :
    Continuous (fun p : unitInterval × ℂ ↦ capComplex p.1 p.2) := by
  unfold capComplex
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

theorem cap_bounds (η : unitInterval) {z : GenusTwo.Disk}
    (hz : z ∈ HalfWindow.closedHalf true) :
    ‖capComplex η z.1‖ = 1 - (η : ℝ) * z.1.im ∧
      0 < 1 - (η : ℝ) * z.1.im ∧ ‖capComplex η z.1‖ ≤ 1 := by
  have hzN : ‖z.1‖ ≤ 1 / 2 := hz.1
  have hzY : 0 ≤ z.1.im := hz.2
  have hzY1 : z.1.im ≤ 1 / 2 := (Complex.im_le_norm _).trans hzN
  have hzX : |z.1.re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans hzN
  have hη0 := η.2.1
  have hη1 := η.2.2
  have hx : |(η : ℝ) * z.1.re| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hη0]
    nlinarith [abs_nonneg z.1.re]
  have hx2 : 0 ≤ 1 - ((η : ℝ) * z.1.re) ^ 2 := by
    obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
    nlinarith
  have hs := Real.sq_sqrt hx2
  have hn : ‖(⟨Real.sqrt (1 - ((η : ℝ) * z.1.re) ^ 2), (η : ℝ) * z.1.re⟩ : ℂ)‖ = 1 := by
    have hsq := Complex.sq_norm (⟨Real.sqrt (1 - ((η : ℝ) * z.1.re) ^ 2),
      (η : ℝ) * z.1.re⟩ : ℂ)
    rw [Complex.normSq_apply] at hsq
    nlinarith [norm_nonneg (⟨Real.sqrt (1 - ((η : ℝ) * z.1.re) ^ 2),
      (η : ℝ) * z.1.re⟩ : ℂ)]
  have hr : 0 < 1 - (η : ℝ) * z.1.im := by nlinarith
  have hnorm : ‖capComplex η z.1‖ = 1 - (η : ℝ) * z.1.im := by
    rw [capComplex, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  exact ⟨hnorm, hr, by rw [hnorm]; nlinarith⟩

def capDisk (η : unitInterval) : C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun z ↦ ⟨capComplex η (HalfWindow.halfEmbedding true z).1,
      mem_closedBall_zero_iff.mpr (cap_bounds η
        (HalfWindow.halfEmbedding_range true ▸ Set.mem_range_self z)).2.2⟩, by
    apply Continuous.subtype_mk
    exact capComplex_continuous.comp (continuous_const.prodMk
      (continuous_subtype_val.comp (HalfWindow.halfEmbedding true).continuous))⟩

theorem capDisk_joint_continuous :
    Continuous (fun p : unitInterval × GenusTwo.Disk ↦ capDisk p.1 p.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × GenusTwo.Disk ↦
    capComplex p.1 (HalfWindow.halfEmbedding true p.2).1)
  exact capComplex_continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp ((HalfWindow.halfEmbedding true).continuous.comp continuous_snd)))

theorem capDisk_injective {η : unitInterval} (hη : 0 < η) :
    Function.Injective (capDisk η) := by
  intro z w he
  let u := HalfWindow.halfEmbedding true z
  let v := HalfWindow.halfEmbedding true w
  have hu : u ∈ HalfWindow.closedHalf true :=
    HalfWindow.halfEmbedding_range true ▸ Set.mem_range_self z
  have hv : v ∈ HalfWindow.closedHalf true :=
    HalfWindow.halfEmbedding_range true ▸ Set.mem_range_self w
  have hn := congrArg (fun t : GenusTwo.Disk ↦ ‖t.1‖) he
  change ‖capComplex η u.1‖ = ‖capComplex η v.1‖ at hn
  rw [(cap_bounds η hu).1, (cap_bounds η hv).1] at hn
  have hy : u.1.im = v.1.im := by
    have hη' : (0 : ℝ) < η := hη
    nlinarith
  have hi := congrArg (fun t : GenusTwo.Disk ↦ t.1.im) he
  change (capComplex η u.1).im = (capComplex η v.1).im at hi
  simp only [capComplex, Complex.smul_im] at hi
  have hr := (cap_bounds η hu).2.1
  have hx : u.1.re = v.1.re := by
    rw [← hy] at hi
    have hη' : (0 : ℝ) < η := hη
    change (1 - (η : ℝ) * u.1.im) * ((η : ℝ) * u.1.re) =
      (1 - (η : ℝ) * u.1.im) * ((η : ℝ) * v.1.re) at hi
    exact mul_left_cancel₀ hη'.ne' (mul_left_cancel₀ hr.ne' hi)
  apply HalfWindow.halfEmbedding_injective true
  exact Subtype.ext (Complex.ext hx hy)

theorem capDisk_inside {η : unitInterval} (hη : 0 < η) {z : GenusTwo.Disk}
    (hz : z ∈ SurfaceCurves.diskInterior) : ‖(capDisk η z).1‖ < 1 := by
  have hu := (HalfWindow.halfEmbedding_inside_iff true z).mp hz
  have huc : HalfWindow.halfEmbedding true z ∈ HalfWindow.closedHalf true := ⟨hu.1.le, hu.2.le⟩
  change ‖capComplex η (HalfWindow.halfEmbedding true z).1‖ < 1
  rw [(cap_bounds η huc).1]
  have hη' : (0 : ℝ) < η := hη
  have hy : 0 < (HalfWindow.halfEmbedding true z).1.im := hu.2
  nlinarith

@[simp] theorem capDisk_zero (z : GenusTwo.Disk) : capDisk 0 z = DiskArc.Patch.discOne := by
  apply Subtype.ext
  apply Complex.ext <;> simp [capDisk, capComplex, DiskArc.Patch.discOne]

theorem boundary_near_one_in_range {η : unitInterval} (hη : 0 < η)
    {z : GenusTwo.Disk} (hzn : ‖z.1‖ = 1) (hzr : 0 < z.1.re)
    (hzi : |z.1.im| < (η : ℝ) / 4) : z ∈ Set.range (capDisk η) := by
  have hη' : (0 : ℝ) < η := hη
  let u : GenusTwo.Disk := ⟨((z.1.im / (η : ℝ) : ℝ) : ℂ), by
    apply mem_closedBall_zero_iff.mpr
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hη']
    exact (div_lt_iff₀ hη').mpr (by linarith) |>.le⟩
  have hu : u ∈ HalfWindow.closedHalf true := by
    constructor
    · change ‖((z.1.im / (η : ℝ) : ℝ) : ℂ)‖ ≤ 1 / 2
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hη']
      exact (div_le_iff₀ hη').mpr (by linarith)
    · change 0 ≤ (((z.1.im / (η : ℝ) : ℝ) : ℂ)).im
      simp
  obtain ⟨w, hw⟩ : u ∈ Set.range (HalfWindow.halfEmbedding true) :=
    HalfWindow.halfEmbedding_range true ▸ hu
  refine ⟨w, ?_⟩
  apply Subtype.ext
  change capComplex η (HalfWindow.halfEmbedding true w).1 = z.1
  rw [hw]
  have hxx : 0 ≤ 1 - z.1.im ^ 2 := by
    have hn := Complex.sq_norm z.1
    rw [hzn, Complex.normSq_apply] at hn
    nlinarith [sq_nonneg z.1.re]
  have hs : Real.sqrt (1 - z.1.im ^ 2) = z.1.re := by
    have hn := Complex.sq_norm z.1
    rw [hzn, Complex.normSq_apply] at hn
    have hs := Real.sq_sqrt hxx
    nlinarith [Real.sqrt_nonneg (1 - z.1.im ^ 2)]
  have hdiv : (η : ℝ) * (z.1.im / (η : ℝ)) = z.1.im := mul_div_cancel₀ _ hη'.ne'
  apply Complex.ext <;> simp [capComplex, u, hdiv, hs]

/-- Shrink an exhibited disk at a boundary point while keeping all nearby
points of the old frontier on the new frontier. -/
theorem exists_boundary_cap (hJ : JordanSchoenflies) {E : Set Space} (P : DiskPatch E)
    {x : Space} (hx : x ∈ frontier E) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ K : Set Space, ∃ _PK : DiskPatch K, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ K ⊆ E ∧ K ⊆ O ∧
      frontier E ∩ U ⊆ frontier K ∧ interior K ⊆ interior E := by
  let q := (DiskArc.Patch.patchCoordinates P).atBoundary P.closed x hx
  have hq1 : q.map DiskArc.Patch.discOne = x :=
    DiskArc.Patch.Coordinates.atBoundary_one _ P.closed x hx
  let f : C(unitInterval × GenusTwo.Disk, Space) :=
    ⟨fun p ↦ q.map (capDisk p.1 p.2), q.map.continuous.comp capDisk_joint_continuous⟩
  have hpre : IsOpen (f ⁻¹' O) := hO.preimage f.continuous
  have hzero : ({0} : Set unitInterval) ×ˢ (Set.univ : Set GenusTwo.Disk) ⊆ f ⁻¹' O := by
    rintro ⟨η, z⟩ ⟨hη, _⟩
    obtain rfl := Set.mem_singleton_iff.mp hη
    change q.map (capDisk 0 z) ∈ O
    rw [capDisk_zero, hq1]
    exact hxO
  obtain ⟨V, W, hV, _, h0V, hUW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hpre hzero
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV 0 (h0V (Set.mem_singleton _))
  let η : unitInterval := ⟨min (δ / 2) (1 / 2),
    (lt_min (by linarith) (by norm_num)).le, (min_le_right _ _).trans (by norm_num)⟩
  have hη : 0 < η := by
    change (0 : ℝ) < min (δ / 2) (1 / 2)
    exact lt_min (by linarith) (by norm_num)
  have hηV : η ∈ V := by
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (η : ℝ) 0 < δ
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < η from hη)]
    exact (min_le_left (δ / 2) (1 / 2)).trans_lt (by linarith)
  let F := q.map.comp (capDisk η)
  have hFi : Function.Injective F := q.injective.comp (capDisk_injective hη)
  obtain ⟨⟨PK⟩, hKi, _⟩ := diskPatch_of_embedding hJ F hFi
  have hKE : Set.range F ⊆ E := by
    rintro y ⟨z, rfl⟩
    exact (q.equiv (capDisk η z)).2
  have hKO : Set.range F ⊆ O := by
    rintro y ⟨z, rfl⟩
    have hh : (η, z) ∈ f ⁻¹' O := hVW ⟨hηV, hUW (Set.mem_univ z)⟩
    exact hh
  have hKint : interior (Set.range F) ⊆ interior E := by
    rw [hKi]
    rintro y ⟨z, hz, rfl⟩
    exact (q.inside _).mpr (capDisk_inside hη hz)
  let B : Set GenusTwo.Disk := {z | (η : ℝ) / 4 ≤ |z.1.im| ∨ z.1.re ≤ 0}
  have hB : IsClosed B := (isClosed_le continuous_const
    ((Complex.continuous_im.comp continuous_subtype_val).abs)).union
      (isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const)
  have hQB : IsClosed (q.map '' B) := (hB.isCompact.image q.map.continuous).isClosed
  have hxB : x ∉ q.map '' B := by
    rintro ⟨z, hz, hzx⟩
    have he : z = DiskArc.Patch.discOne := q.injective (hzx.trans hq1.symm)
    rw [he] at hz
    have hη' : (0 : ℝ) < η := hη
    rcases hz with hz | hz <;> norm_num [DiskArc.Patch.discOne] at hz
    linarith
  let U := O ∩ (q.map '' B)ᶜ
  refine ⟨Set.range F, PK, U, hO.inter hQB.isOpen_compl, ⟨hxO, hxB⟩,
    Set.inter_subset_left, hKE, hKO, ?_, hKint⟩
  rintro y ⟨hyfr, _, hyB⟩
  let z := q.equiv.symm ⟨y, P.closed.frontier_subset hyfr⟩
  have hzy : q.map z = y := by simp [DiskArc.Patch.Coordinates.map, z]
  have hzn : ‖z.1‖ = 1 := (q.boundary z).mp (by
    change q.map z ∈ frontier E
    rw [hzy]
    exact hyfr)
  have hzB : z ∉ B := fun hz ↦ hyB ⟨z, hz, hzy⟩
  have hzr : 0 < z.1.re := lt_of_not_ge (fun h ↦ hzB (Or.inr h))
  have hzi : |z.1.im| < (η : ℝ) / 4 := lt_of_not_ge (fun h ↦ hzB (Or.inl h))
  obtain ⟨w, hw⟩ := boundary_near_one_in_range hη hzn hzr hzi
  have hyK : y ∈ Set.range F := ⟨w, by change q.map (capDisk η w) = y; rw [hw, hzy]⟩
  rw [PK.closed.frontier_eq]
  exact ⟨hyK, fun hi ↦ hyfr.2 (hKint hi)⟩

/-- A local free side can be made arbitrarily small without losing the
physical boundary segment it already contains. -/
theorem shrink_local_side (hJ : JordanSchoenflies) {R A K V : Set Space}
    (P : DiskPatch K) (hV : IsOpen V) (hfront : R ∩ V ⊆ frontier K)
    (hfree : Disjoint A (interior K)) {x : Space} (hxR : x ∈ R) (hxV : x ∈ V)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ L : Set Space, ∃ _PL : DiskPatch L, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ L ⊆ O ∧ R ∩ U ⊆ frontier L ∧
      Disjoint A (interior L) := by
  obtain ⟨L, PL, U, hU, hxU, hUO, _, hLO, hUL, hLI⟩ :=
    exists_boundary_cap hJ P (hfront ⟨hxR, hxV⟩) (hO.inter hV) ⟨hxO, hxV⟩
  refine ⟨L, PL, U, hU, hxU, fun y hy ↦ (hUO hy).1,
    fun y hy ↦ (hLO hy).1, ?_, hfree.mono_right hLI⟩
  intro y hy
  exact hUL ⟨hfront ⟨hy.1, (hUO hy.2).2⟩, hy.2⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.Cap
