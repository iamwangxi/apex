import Topo.OpenEdgeTwoRays
import Topo.OpenEdgeLocalFlatness

/-! Two explicit angular sectors are the sides of two distinct radial germs. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute

def angular (u : ℂ) (t : unitInterval) : ℂ := u * (circleCut t : ℂ)

theorem angular_continuous (u : ℂ) : Continuous (angular u) :=
  continuous_const.mul (continuous_subtype_val.comp circleCut_continuous)

@[simp] theorem angular_zero (u : ℂ) : angular u 0 = u := by simp [angular]
@[simp] theorem angular_one (u : ℂ) : angular u 1 = u := by simp [angular]

theorem norm_angular {u : ℂ} (hu : ‖u‖ = 1) (t : unitInterval) :
    ‖angular u t‖ = 1 := by simp [angular, norm_mul, hu]

theorem angular_injective {u : ℂ} (hu : ‖u‖ = 1)
    {s t : unitInterval} (hs : s ≠ 1) (ht : t ≠ 1)
    (he : angular u s = angular u t) : s = t := by
  have hu0 : u ≠ 0 := by intro he; simpa [he] using hu
  have hc : circleCut s = circleCut t := Circle.coe_injective (mul_left_cancel₀ hu0 he)
  have h := congrArg circleSection hc
  simpa only [circleSection_cut hs, circleSection_cut ht] using h

theorem angular_represent {u : ℂ} (hu : ‖u‖ = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ t : unitInterval, t < 1 ∧ angular u t = z := by
  let a : Circle := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let b : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨circleSection (a⁻¹ * b), circleSection_lt_one _, ?_⟩
  change (a : ℂ) * (circleCut (circleSection (a⁻¹ * b)) : ℂ) = (b : ℂ)
  rw [circleCut_section]
  exact congrArg (fun c : Circle ↦ (c : ℂ))
    (show a * (a⁻¹ * b) = b by simp)

theorem angular_split {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) :
    ∃ t : unitInterval, 0 < t ∧ t < 1 ∧ angular u t = v := by
  obtain ⟨t, ht1, ht⟩ := angular_represent hu hv
  have ht0 : t ≠ 0 := by
    intro he
    subst t
    exact huv (by simpa using ht)
  exact ⟨t, unitInterval.pos_iff_ne_zero.mpr ht0, ht1, ht⟩

def angleSector (s : unitInterval) (b : Bool) : Set unitInterval :=
  if b then Set.Ioo s 1 else Set.Ioo 0 s

def sectorMap (u : ℂ) (p : ℝ × unitInterval) : ℂ := p.1 • angular u p.2

def sector (u : ℂ) (R : ℝ) (s : unitInterval) (b : Bool) : Set ℂ :=
  sectorMap u '' (Set.Ioo 0 R ×ˢ angleSector s b)

theorem sectorMap_continuous (u : ℂ) : Continuous (sectorMap u) :=
  continuous_fst.smul ((angular_continuous u).comp continuous_snd)

theorem sector_preconnected (u : ℂ) (R : ℝ) (s : unitInterval) (b : Bool) :
    IsPreconnected (sector u R s b) := by
  change IsPreconnected (sectorMap u '' (Set.Ioo 0 R ×ˢ angleSector s b))
  apply IsPreconnected.image _ (sectorMap u) (sectorMap_continuous u).continuousOn
  cases b <;> exact isPreconnected_Ioo.prod isPreconnected_Ioo

theorem sector_subset {u v : ℂ} (hu : ‖u‖ = 1) {R : ℝ} {s : unitInterval}
    (hs0 : 0 < s) (hs1 : s < 1) (hsv : angular u s = v) (b : Bool) :
    sector u R s b ⊆ Metric.ball 0 R \ (ray u R ∪ ray v R) := by
  rintro z ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
  have ht0 : 0 < t := by
    cases b
    · exact ht.1
    · exact hs0.trans ht.1
  have ht1 : t < 1 := by
    cases b
    · exact ht.2.trans hs1
    · exact ht.2
  have hts : t ≠ s := by
    cases b
    · exact ne_of_lt ht.2
    · exact ne_of_gt ht.1
  have hn : ‖sectorMap u (r, t)‖ = r := by
    simp only [sectorMap, norm_smul, norm_angular hu, mul_one, Real.norm_eq_abs,
      abs_of_pos hr.1]
  refine ⟨?_, ?_⟩
  · simpa only [Metric.mem_ball, dist_zero_right, hn] using hr.2
  · rintro (⟨r', hr', he⟩ | ⟨r', hr', he⟩)
    · have hn' := congrArg norm he
      simp only [hn, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr'.1] at hn'
      subst r'
      have htU : angular u t = u := by
        have h := congrArg (fun z : ℂ ↦ r⁻¹ • z) he
        simpa only [sectorMap, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul] using h
      have htZ : t = 0 := angular_injective hu (ne_of_lt ht1) (by norm_num)
        (htU.trans (angular_zero u).symm)
      exact (ne_of_gt ht0) htZ
    · have hv : ‖v‖ = 1 := hsv ▸ norm_angular hu s
      have hn' := congrArg norm he
      simp only [hn, norm_smul, hv, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr'.1] at hn'
      subst r'
      have htV : angular u t = v := by
        have h := congrArg (fun z : ℂ ↦ r⁻¹ • z) he
        simpa only [sectorMap, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul] using h
      exact hts (angular_injective hu (ne_of_lt ht1) (ne_of_lt hs1) (htV.trans hsv.symm))

theorem sector_cover {u v : ℂ} (hu : ‖u‖ = 1) {R : ℝ} {s : unitInterval}
    (hs0 : 0 < s) (hs1 : s < 1) (hsv : angular u s = v) (hR : 0 < R) :
    Metric.ball 0 R \ (ray u R ∪ ray v R) ⊆
      sector u R s false ∪ sector u R s true := by
  rintro z ⟨hzR, hzray⟩
  have hz : z ≠ 0 := by
    intro he
    subst z
    exact hzray (Or.inl ⟨0, ⟨le_rfl, hR.le⟩, by simp⟩)
  obtain ⟨t, ht1, ht⟩ := angular_represent hu (norm_direction hz)
  have hrR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hzR
  have he : z = ‖z‖ • angular u t := by rw [ht, norm_smul_direction]
  have ht0 : 0 < t := by
    apply unitInterval.pos_iff_ne_zero.mpr
    intro he0
    subst t
    exact hzray (Or.inl ⟨‖z‖, ⟨norm_nonneg _, hrR.le⟩, by simpa using he⟩)
  have hts : t ≠ s := by
    intro het
    subst t
    exact hzray (Or.inr ⟨‖z‖, ⟨norm_nonneg _, hrR.le⟩, by simpa only [hsv] using he⟩)
  rcases lt_or_gt_of_ne hts with htS | htS
  · exact Or.inl ⟨(‖z‖, t), ⟨⟨norm_pos_iff.mpr hz, hrR⟩, ⟨ht0, htS⟩⟩, he.symm⟩
  · exact Or.inr ⟨(‖z‖, t), ⟨⟨norm_pos_iff.mpr hz, hrR⟩, ⟨htS, ht1⟩⟩, he.symm⟩

/-- Every point of either axis ray inside the open ball approaches BOTH sectors. -/
theorem sector_axis_closure {u v : ℂ} {R : ℝ} {s : unitInterval}
    (hs0 : 0 < s) (hs1 : s < 1) (hsv : angular u s = v) (hR : 0 < R)
    {r : ℝ} (hr0 : 0 ≤ r) (hrR : r < R) (b : Bool) :
    r • u ∈ closure (sector u R s b) ∧ r • v ∈ closure (sector u R s b) := by
  have hr : r ∈ closure (Set.Ioo 0 R) := by
    rw [closure_Ioo hR.ne]
    exact ⟨hr0, hrR.le⟩
  have hv : s ∈ closure (angleSector s b) := by
    cases b
    · change s ∈ closure (Set.Ioo 0 s)
      rw [closure_Ioo hs0.ne]
      exact ⟨hs0.le, le_rfl⟩
    · change s ∈ closure (Set.Ioo s 1)
      rw [closure_Ioo hs1.ne]
      exact ⟨le_rfl, hs1.le⟩
  have hu : (if b then (1 : unitInterval) else 0) ∈ closure (angleSector s b) := by
    cases b
    · change (0 : unitInterval) ∈ closure (Set.Ioo 0 s)
      rw [closure_Ioo hs0.ne]
      exact ⟨le_rfl, hs0.le⟩
    · change (1 : unitInterval) ∈ closure (Set.Ioo s 1)
      rw [closure_Ioo hs1.ne]
      exact ⟨hs1.le, le_rfl⟩
  constructor
  · have h := (sectorMap_continuous u).continuousOn.image_closure
      (show sectorMap u (r, if b then 1 else 0) ∈
        sectorMap u '' closure (Set.Ioo 0 R ×ˢ angleSector s b) from
        ⟨_, by rw [closure_prod_eq]; exact ⟨hr, hu⟩, rfl⟩)
    cases b <;> simpa only [sector, sectorMap, Bool.false_eq_true, ↓reduceIte,
      angular_zero, angular_one] using h
  · have h := (sectorMap_continuous u).continuousOn.image_closure
      (show sectorMap u (r, s) ∈
        sectorMap u '' closure (Set.Ioo 0 R ×ˢ angleSector s b) from
        ⟨_, by rw [closure_prod_eq]; exact ⟨hr, hv⟩, rfl⟩)
    simpa only [sector, sectorMap, hsv] using h

end Topo.OpenEdgeFlatness
