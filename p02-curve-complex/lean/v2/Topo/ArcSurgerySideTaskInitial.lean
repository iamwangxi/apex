import Topo.ArcSurgerySideInitialEndpoint

/-! Parameter and physical local constructions for the initial crossing prefix. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.Initial
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem raw_mid : D.raw.param mid = w.param D.time := by
  change joinedPath D.stem D.back D.joint mid = _
  simp only [joinedPath, arcPath, Path.trans_apply, Path.cast_coe]
  split_ifs with h
  · have he : (⟨2 * (mid : ℝ),
        by constructor <;> norm_num [mid]⟩ : unitInterval) = 1 := by
      apply Subtype.ext
      norm_num [mid]
    rw [he]
    change w.param (affI 0 D.time 1) = _
    rw [affI_one]
  · norm_num [mid] at h

theorem raw_after_mid_mem_back {u : unitInterval} (hu : mid < u) :
    D.raw.param u ∈ Set.range D.back := by
  change joinedPath D.stem D.back D.joint u ∈ _
  simp only [joinedPath, arcPath, Path.trans_apply, Path.cast_coe]
  split_ifs with h
  · have hu' : (1 / 2 : ℝ) < u := hu
    exact False.elim (hu'.not_ge h)
  · exact Set.mem_range_self _

theorem suffix_subset_back {c : unitInterval} (hc : mid < c) :
    D.raw.param '' Set.Icc c 1 ⊆ Set.range D.back := by
  rintro x ⟨u, hu, rfl⟩
  exact raw_after_mid_mem_back D (hc.trans_le hu.1)

theorem suffix_disjoint_stem (hne : D.raw.first ≠ D.raw.last)
    {c : unitInterval} (hc : mid < c) :
    Disjoint (D.raw.param '' Set.Icc c 1) (Set.range D.stem) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨u, hu, rfl⟩ hstem
  have hback := raw_after_mid_mem_back D (hc.trans_le hu.1)
  have hhit : D.raw.param u = w.param D.time :=
    Set.mem_singleton_iff.mp (D.stem_back_meet hne ▸ ⟨hstem, hback⟩)
  have hum : u = mid := (D.raw.segment hne).injective (hhit.trans (raw_mid D).symm)
  exact (hc.trans_le hu.1).ne' hum

theorem suffix_fields (hne : D.raw.first ≠ D.raw.last)
    {c : unitInterval} (hc : mid < c) :
    D.raw.param '' Set.Icc c 1 ⊆ Set.range D.back ∧
      Disjoint (D.raw.param '' Set.Icc c 1) (Set.range D.stem) :=
  ⟨suffix_subset_back D hc, suffix_disjoint_stem D hne hc⟩

theorem raw_stem_param (u : unitInterval) :
    D.raw.param (affI 0 mid u) = D.stem u := by
  change joinedPath D.stem D.back D.joint (affI 0 mid u) = _
  simp only [joinedPath, arcPath, Path.trans_apply, Path.cast_coe]
  split_ifs with h
  · apply congrArg D.stem
    apply Subtype.ext
    simp only [affI_val, Set.Icc.coe_zero, mid, mul_zero, zero_add]
    ring
  · have hle := (affI_mem_Icc (show (0 : unitInterval) ≤ mid by
        change (0 : ℝ) ≤ 1 / 2; norm_num) u).2
    exact False.elim (h hle)

theorem raw_back_param (u : unitInterval) :
    D.raw.param (affI mid 1 u) = D.back u := by
  change joinedPath D.stem D.back D.joint (affI mid 1 u) = _
  simp only [joinedPath, arcPath, Path.trans_apply, Path.cast_coe]
  split_ifs with h
  · have hu0 : u = 0 := by
      apply Subtype.ext
      have h' : (1 - (u : ℝ)) * (1 / 2) + (u : ℝ) * 1 ≤ 1 / 2 := h
      change (u : ℝ) = 0
      linarith [u.2.1]
    subst u
    have he : (⟨2 * (affI mid 1 0 : ℝ),
        (unitInterval.mul_pos_mem_iff zero_lt_two).2
          ⟨(affI mid 1 0).2.1, h⟩⟩ : unitInterval) = 1 := by
      apply Subtype.ext
      norm_num [affI_val, mid]
    rw [he]
    exact D.joint
  · apply congrArg D.back
    apply Subtype.ext
    simp only [affI_val, Set.Icc.coe_one, mid]
    ring

theorem raw_stem_image :
    D.raw.param '' Set.Icc (0 : unitInterval) mid = Set.range D.stem := by
  have hm : (0 : unitInterval) < mid := by change (0 : ℝ) < 1 / 2; norm_num
  apply Set.Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := affI_surj hm hu
    rw [← hv, raw_stem_param]
    exact Set.mem_range_self _
  · rintro x ⟨u, rfl⟩
    exact ⟨affI 0 mid u, affI_mem_Icc hm.le u, raw_stem_param D u⟩

theorem prefix_contains_stem {c : unitInterval} (hc : mid ≤ c) :
    Set.range D.stem ⊆ D.raw.param '' Set.Icc (0 : unitInterval) c := by
  rw [← raw_stem_image D]
  exact Set.image_mono (Set.Icc_subset_Icc le_rfl hc)

theorem raw_before_mid_mem_stem {u : unitInterval} (hu : u ≤ mid) :
    D.raw.param u ∈ Set.range D.stem := by
  rw [← raw_stem_image D]
  exact ⟨u, ⟨u.2.1, hu⟩, rfl⟩

theorem raw_before_mid_not_back (hne : D.raw.first ≠ D.raw.last)
    {u : unitInterval} (hu : u < mid) : D.raw.param u ∉ Set.range D.back := by
  intro hb
  have he : D.raw.param u = w.param D.time := Set.mem_singleton_iff.mp
    (D.stem_back_meet hne ▸ ⟨raw_before_mid_mem_stem D hu.le, hb⟩)
  exact hu.ne ((D.raw.segment hne).injective (he.trans (raw_mid D).symm))

theorem raw_before_mid_not_old (hne : D.raw.first ≠ D.raw.last)
    {u : unitInterval} (hu0 : 0 < u) (hum : u < mid) : D.raw.param u ∉ a.carrier := by
  intro ha
  have hu1 : u < 1 := hum.trans (show mid < (1 : unitInterval) by
    change (1 / 2 : ℝ) < 1; norm_num)
  have hh : D.raw.param u ∈ D.raw.carrier ∩ a.toArc.interior :=
    ⟨Set.mem_range_self u, ha, D.raw.avoids u hu0.ne' hu1.ne⟩
  rw [D.raw_old_interior] at hh
  exact raw_before_mid_not_back D hne hum hh.1

theorem reverse_raw_eq_outside_old {x : Space} (hx : x ∉ a.carrier) :
    x ∈ D.reverse.raw.carrier ↔ x ∈ D.raw.carrier := by
  rw [D.reverse.raw_carrier, D.raw_carrier]
  change x ∈ Set.range D.stem ∪ Set.range D.forward ↔
    x ∈ Set.range D.stem ∪ Set.range D.back
  constructor
  · rintro (hs | ⟨u, hu⟩)
    · exact Or.inl hs
    · exact False.elim (hx ⟨affI D.oldTime 1 u, (D.forward_apply u).symm.trans hu⟩)
  · rintro (hs | ⟨u, hu⟩)
    · exact Or.inl hs
    · exact False.elim (hx ⟨affI D.oldTime 0 u, hu⟩)

/-- Rebuild a local band while retaining its actual entry into the parent disk. -/
theorem band_of_local_side (hne : D.raw.first ≠ D.raw.last)
    {s t : unitInterval} (hst : s < t)
    {x : Space} (P : Global.SideAt D.raw.carrier a.toArc.interior x)
    (hsource : D.raw.param '' Set.Icc s t ⊆ P.neighborhood) :
    ∃ B : PositiveBands.Data D s t,
      Set.range B.map ⊆ P.disk ∩ P.neighborhood ∧
      B.map '' RectSeam.offBottom ⊆ interior P.disk := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI s t u),
      D.raw.param.continuous.comp (affI_continuous s t)⟩
  have hψi : Function.Injective ψ :=
    (D.raw.segment hne).injective.comp (affI_injective hst)
  have himage : Set.range ψ = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI s t u, affI_mem_Icc hst.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hst hu
      exact ⟨v, by change D.raw.param (affI s t v) = _; rw [hv]⟩
  have hψR : Set.range ψ ⊆ D.raw.carrier := by
    rintro y ⟨u, rfl⟩
    exact Set.mem_range_self _
  have hψfront : Set.range ψ ⊆ frontier P.disk := by
    intro y hy
    exact P.boundary ⟨hψR hy, hsource (himage ▸ hy)⟩
  have hraw : (D.raw.carrier ∩ P.disk) ∩ P.neighborhood ⊆ frontier P.disk :=
    fun y hy ↦ P.boundary ⟨hy.1.1, hy.2⟩
  obtain ⟨f, hfi, hbase, hsub, hbottom, hfree, hexact, hinside⟩ :=
    EntryBand.exists_free_band P.patch hψi hψfront hψR P.open_neighborhood
      (himage ▸ hsource) hraw (P.avoids.mono_right Set.inter_subset_left)
  rw [himage] at hexact
  exact ⟨⟨f, hfi, hbase, hexact, hbottom, hfree⟩, hsub, hinside⟩

/-- The initial marked endpoint has a positive band in every endpoint configuration. -/
theorem exists_start_band (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hne : D.raw.first ≠ D.raw.last) :
    ∃ b : unitInterval, 0 < b ∧ b < mid ∧
      ∃ P : Global.SideAt D.raw.carrier a.toArc.interior (mark w.first),
      ∃ B : PositiveBands.Data D 0 b,
        Set.range B.map ⊆ P.disk ∩ P.neighborhood ∧
        B.map '' RectSeam.offBottom ⊆ interior P.disk := by
  obtain ⟨⟨K, PK, U, hU, hxU, hfront, hfree⟩, _⟩ :=
    D.exists_raw_endpoint_patches ht hJ hne
  let P : Global.SideAt D.raw.carrier a.toArc.interior (mark w.first) :=
    ⟨K, PK, U, hU, hxU, hfront, hfree⟩
  obtain ⟨ε, hε, hsmall⟩ := NormalEntry.initial_open_segment D.raw.param hU
    (D.raw.start ▸ hxU)
  have hm : (0 : unitInterval) < mid := by change (0 : ℝ) < 1 / 2; norm_num
  let q := affI 0 mid mid
  have hq := affI_lt hm hm (show mid < (1 : unitInterval) by
    change (1 / 2 : ℝ) < 1; norm_num)
  let b := min ε q
  have hb : 0 < b := lt_min hε hq.1
  have hbm : b < mid := (min_le_right _ _).trans_lt hq.2
  have hsource : D.raw.param '' Set.Icc 0 b ⊆ P.neighborhood := by
    rintro y ⟨u, hu, rfl⟩
    exact hsmall u (hu.2.trans (min_le_left _ _))
  obtain ⟨B, hsub, hinside⟩ := band_of_local_side D hne hb P hsource
  exact ⟨b, hb, hbm, P, B, hsub, hinside⟩

/-- A crossing neighborhood contains a complete interval on both sides of `mid`. -/
theorem crossing_interval {U : Set Space} (hU : IsOpen U)
    (hxU : w.param D.time ∈ U) :
    ∃ s c : unitInterval, 0 < s ∧ s < mid ∧ mid < c ∧ c < 1 ∧
      D.raw.param '' Set.Icc s c ⊆ U := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage D.raw.param.continuous) mid (by
      change D.raw.param mid ∈ U
      rw [raw_mid]; exact hxU)
  let δ : ℝ := min (r / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  let s : unitInterval := ⟨1 / 2 - δ, by constructor <;> linarith⟩
  let c : unitInterval := ⟨1 / 2 + δ, by constructor <;> linarith⟩
  have hs0 : 0 < s := by change (0 : ℝ) < 1 / 2 - δ; linarith
  have hsm : s < mid := by change (1 / 2 - δ : ℝ) < 1 / 2; linarith
  have hmc : mid < c := by change (1 / 2 : ℝ) < 1 / 2 + δ; linarith
  have hc1 : c < 1 := by change (1 / 2 + δ : ℝ) < 1; linarith
  refine ⟨s, c, hs0, hsm, hmc, hc1, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  apply hball
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  change |(u : ℝ) - 1 / 2| < r
  have hlo : 1 / 2 - δ ≤ (u : ℝ) := hu.1
  have hhi : (u : ℝ) ≤ 1 / 2 + δ := hu.2
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hδr

/-- A physical positive-width band crosses the true join and has the required
complete suffix separation. Its left endpoint is still strictly positive. -/
theorem exists_crossing_band (hJ : JordanSchoenflies)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last) :
    ∃ s c : unitInterval, 0 < s ∧ s < mid ∧ mid < c ∧ c < 1 ∧
      D.raw.param '' Set.Icc c 1 ⊆ Set.range D.back ∧
      Disjoint (D.raw.param '' Set.Icc c 1) (Set.range D.stem) ∧
      ∃ P : Global.SideAt D.raw.carrier a.toArc.interior (w.param D.time),
      Disjoint P.disk marks ∧ ∃ B : PositiveBands.Data D s c,
        Set.range B.map ⊆ P.disk ∩ P.neighborhood ∧
        B.map '' RectSeam.offBottom ⊆ interior P.disk := by
  obtain ⟨K, PK, U, hU, hxU, _, _, hKm, hfront, hfree⟩ :=
    D.exists_raw_corner_patch hJ hf isOpen_univ (Set.mem_univ _)
  let P : Global.SideAt D.raw.carrier a.toArc.interior (w.param D.time) :=
    ⟨K, PK, U, hU, hxU, hfront, hfree⟩
  obtain ⟨s, c, hs0, hsm, hmc, hc1, hsource⟩ := crossing_interval D hU hxU
  obtain ⟨B, hsub, hinside⟩ := band_of_local_side D hne (hsm.trans hmc) P hsource
  obtain ⟨hback, hstem⟩ := suffix_fields D hne hmc
  exact ⟨s, c, hs0, hsm, hmc, hc1, hback, hstem, P, hKm, B, hsub, hinside⟩

theorem stem_neighborhood_interval {r : unitInterval} (hr0 : 0 < r) (hrm : r < mid)
    {U : Set Space} (hU : IsOpen U) (hxU : D.raw.param r ∈ U) :
    ∃ d e : unitInterval, 0 < d ∧ d < r ∧ r < e ∧ e < mid ∧
      D.raw.param '' Set.Icc d e ⊆ U := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    (hU.preimage D.raw.param.continuous) r hxU
  have hr0' : (0 : ℝ) < r := hr0
  have hrm' : (r : ℝ) < 1 / 2 := hrm
  let δ : ℝ := min (ρ / 2) (min ((r : ℝ) / 2) ((1 / 2 - (r : ℝ)) / 2))
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hδr : δ ≤ (r : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ ≤ (1 / 2 - (r : ℝ)) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let d : unitInterval := ⟨(r : ℝ) - δ, by constructor <;> linarith⟩
  let e : unitInterval := ⟨(r : ℝ) + δ, by constructor <;> linarith⟩
  have hd0 : 0 < d := by change (0 : ℝ) < (r : ℝ) - δ; linarith
  have hdr : d < r := by change (r : ℝ) - δ < (r : ℝ); linarith
  have hre : r < e := by change (r : ℝ) < (r : ℝ) + δ; linarith
  have hem : e < mid := by change (r : ℝ) + δ < 1 / 2; linarith
  refine ⟨d, e, hd0, hdr, hre, hem, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  apply hball
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  have hlo : (r : ℝ) - δ ≤ (u : ℝ) := hu.1
  have hhi : (u : ℝ) ≤ (r : ℝ) + δ := hu.2
  exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hδρ

/-- Every positive portion of the complete stem can be incorporated into the
crossing band. The only remaining endpoint is exactly parameter zero. -/
theorem prepend_to_arbitrarily_small_start (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s₀ c : unitInterval}
    (hs₀ : s₀ < mid) (hmc : mid < c) (B₀ : PositiveBands.Data D s₀ c)
    {ε : unitInterval} (hε : 0 < ε) :
    ∃ s : unitInterval, s < ε ∧ s < mid ∧ Nonempty (PositiveBands.Data D s c) := by
  classical
  let S : Set unitInterval := {s | s < mid ∧ Nonempty (PositiveBands.Data D s c)}
  have hs₀S : s₀ ∈ S := ⟨hs₀, ⟨B₀⟩⟩
  let r := sInf S
  have hrm : r < mid := (sInf_le hs₀S).trans_lt hs₀
  have hrzero : r = 0 := by
    by_contra hn
    have hr0 : 0 < r := lt_of_le_of_ne r.2.1 (Ne.symm hn)
    have hr1 : r < 1 := hrm.trans (show mid < (1 : unitInterval) by
      change (1 / 2 : ℝ) < 1; norm_num)
    have hcut : D.raw.param r ≠ w.param D.time := by
      intro he
      exact hrm.ne ((D.raw.segment hne).injective (he.trans (raw_mid D).symm))
    obtain ⟨F, hFi, hF0, hFm, hFR, hOld⟩ := OrdinaryWindow.free_chart D ht
      (Set.mem_range_self r) (D.raw.avoids r hr0.ne' hr1.ne) hcut
      marks_finite.isClosed.isOpen_compl (D.raw.avoids r hr0.ne' hr1.ne)
    let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
    have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
    have hxU : D.raw.param r ∈ U := ⟨⟨0, by simp⟩, by simp, hF0⟩
    obtain ⟨d, e, _, hdr, hre, hem, hsource⟩ := stem_neighborhood_interval D hr0 hrm hU hxU
    obtain ⟨s, hsS, hse⟩ := sInf_lt_iff.mp hre
    have hrs : r ≤ s := sInf_le hsS
    obtain ⟨hsm, ⟨B⟩⟩ := hsS
    have hs0 : 0 < s := hr0.trans_le hrs
    have hs1 : s < 1 := hsm.trans (show mid < (1 : unitInterval) by
      change (1 / 2 : ℝ) < 1; norm_num)
    have hscut : D.raw.param s ≠ w.param D.time := by
      intro he
      exact hsm.ne ((D.raw.segment hne).injective (he.trans (raw_mid D).symm))
    have hFm' : Disjoint (Set.range F) marks :=
      Set.disjoint_left.mpr (fun y hy hm ↦ hFm hy hm)
    have hsource' : D.raw.param '' Set.Icc d s ⊆ U :=
      (Set.image_mono (Set.Icc_subset_Icc le_rfl hse.le)).trans hsource
    have hnew := InitialExtend.prepend_chart D ht hJ hS hA hne (hdr.trans_le hrs)
      (hsm.trans hmc) hs0 hs1 hscut B F hFi hFm' hFR hOld hsource'
    have hdS : d ∈ S := ⟨hdr.trans hrm, hnew⟩
    exact hdr.not_ge (sInf_le hdS)
  have hrε : sInf S < ε := by change r < ε; rw [hrzero]; exact hε
  obtain ⟨s, hsS, hsε⟩ := sInf_lt_iff.mp hrε
  exact ⟨s, hsε, hsS.1, hsS.2⟩

/-- A shared old terminal mark is handled by selecting one of the actual
Jordan sides of the reversed raw loop. The old arc itself is unrestricted. -/
theorem prepend_shared_first (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) (hshared : w.first = a.last)
    {s c : unitInterval} (hs0 : 0 < s) (hsm : s < mid) (hmc : mid < c)
    (B : PositiveBands.Data D s c) : Nonempty (PositiveBands.Data D 0 c) := by
  obtain ⟨J, _⟩ := D.exists_shared_first_two_sides hJ hne hshared
  have hs1 : s < 1 := hsm.trans (show mid < (1 : unitInterval) by
    change (1 / 2 : ℝ) < 1; norm_num)
  have hcut : D.raw.param s ≠ w.param D.time := by
    intro he
    exact hsm.ne ((D.raw.segment hne).injective (he.trans (raw_mid D).symm))
  let U := a.carrierᶜ
  have hU : IsOpen U := (isCompact_range a.param.continuous).isClosed.isOpen_compl
  have hsU : D.raw.param s ∈ U := raw_before_mid_not_old D hne hs0 hsm
  let g := RectSeam.fiber B.map 0
  have hg0 : g 0 = D.raw.param s := by
    change B.map (0, 0) = _
    rw [B.base, affI_zero]
  obtain ⟨ε, hε, hsmall⟩ := NormalEntry.initial_open_segment g hU (hg0 ▸ hsU)
  let R := g '' Set.Ioc (0 : unitInterval) ε
  have hpre : IsPreconnected R := isPreconnected_Ioc.image g g.continuous.continuousOn
  have hcover : R ⊆ J.side false ∪ J.side true := by
    rw [J.cover]
    rintro y ⟨u, hu, rfl⟩ hrev
    have hraw := (reverse_raw_eq_outside_old D (hsmall u hu.2)).mp hrev
    exact (PositiveBands.normal_free D B 0 hu.1.ne').1 hraw
  obtain ⟨b, hb⟩ : ∃ b : Bool, R ⊆ J.side b := by
    rcases hpre.subset_or_subset (J.open_side false) (J.open_side true) J.disjoint hcover with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let E := closure (J.side b)
  have hfront : frontier E = D.reverse.raw.carrier := J.legal_closedSide_frontier b
  let O := (Set.range D.back)ᶜ
  have hO : IsOpen O := (isCompact_range D.back.continuous).isClosed.isOpen_compl
  have hsourceO : D.raw.param '' Set.Icc (0 : unitInterval) s ⊆ O := by
    rintro y ⟨u, hu, rfl⟩
    exact raw_before_mid_not_back D hne (hu.2.trans_lt hsm)
  have hsourceE : D.raw.param '' Set.Icc (0 : unitInterval) s ⊆ frontier E := by
    rintro y ⟨u, hu, rfl⟩
    rw [hfront, D.reverse.raw_carrier]
    exact Or.inl (raw_before_mid_mem_stem D (hu.2.trans hsm.le))
  have hraw : (D.raw.carrier ∩ E) ∩ O ⊆ frontier E := by
    rintro y ⟨⟨hyr, _⟩, hyO⟩
    rw [D.raw_carrier] at hyr
    rw [hfront, D.reverse.raw_carrier]
    rcases hyr with hs | hb
    · exact Or.inl hs
    · exact False.elim (hyO hb)
  have hOld : Disjoint a.toArc.interior (interior E ∩ O) := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨hi, ho⟩
    have hyold : y ∈ a.carrier := hy.1
    rw [D.old_carrier_split] at hyold
    rcases hyold with hb | hf
    · exact ho hb
    · have hyfr : y ∈ frontier E := by
        rw [hfront, D.reverse.raw_carrier]
        exact Or.inr hf
      exact hyfr.2 hi
  have hboundary : ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier := by
    intro y hy
    rw [hfront]
    exact reverse_raw_eq_outside_old D hy
  have hentry : ∃ η : unitInterval, 0 < η ∧ ∀ u, 0 < u → u < η → g u ∈ interior E := by
    refine ⟨ε, hε, ?_⟩
    intro u hu hεu
    rw [J.legal_closedSide_interior]
    exact hb ⟨u, ⟨hu, hεu.le⟩, rfl⟩
  exact InitialParent.prepend D ht hJ hS hA hne hs0 (hsm.trans hmc) hs0 hs1 hcut B
    (J.legal_diskPatch b) hU hsU hboundary hO hsourceO hsourceE hraw hOld hentry

/-- Complete the initial endpoint after backwards propagation, including the
shared old endpoint case and all old loop configurations. -/
theorem finish_initial_band (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {s₀ c : unitInterval}
    (hs₀ : s₀ < mid) (hmc : mid < c) (B₀ : PositiveBands.Data D s₀ c) :
    Nonempty (PositiveBands.Data D 0 c) := by
  by_cases hs₀zero : s₀ = 0
  · exact ⟨hs₀zero ▸ B₀⟩
  have hs₀pos : 0 < s₀ := lt_of_le_of_ne s₀.2.1 (Ne.symm hs₀zero)
  by_cases hshared : w.first = a.last
  · exact prepend_shared_first D ht hJ hS hA hne hshared hs₀pos hs₀ hmc B₀
  have hnotold : mark w.first ∉ a.carrier := by
    rintro ⟨u, hu⟩
    by_cases hu0 : u = 0
    · have he : a.first = w.first := mark_injective (by simpa [hu0, a.start] using hu)
      exact hne he.symm
    by_cases hu1 : u = 1
    · have he : a.last = w.first := mark_injective (by simpa [hu1, a.finish] using hu)
      exact hshared he.symm
    exact a.avoids u hu0 hu1 (hu ▸ Set.mem_range_self _)
  obtain ⟨F, hFi, hF0, hFO, hFR⟩ := Endpoints.exists_endpoint_ray_chart ht
    (D.raw.segment hne) (show mark w.first ∈ D.raw.carrier from ⟨0, D.raw.start⟩)
    (isCompact_range a.param.continuous).isClosed.isOpen_compl hnotold
  have hFa : Disjoint (Set.range F) a.carrier :=
    Set.disjoint_left.mpr (fun y hy ha ↦ hFO hy ha)
  let U := F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}
  have hU : IsOpen U := HalfWindow.small_round_image_open hJ hFi
  have h0U : D.raw.param 0 ∈ U :=
    ⟨⟨0, by simp⟩, by simp, hF0.trans D.raw.start.symm⟩
  obtain ⟨ε, hε, hsmall⟩ := NormalEntry.initial_open_segment D.raw.param hU h0U
  obtain ⟨s, hsε, hsm, ⟨B⟩⟩ :=
    prepend_to_arbitrarily_small_start D ht hJ hS hA hne hs₀ hmc B₀ hε
  by_cases hs0 : s = 0
  · exact ⟨hs0 ▸ B⟩
  have hspos : 0 < s := lt_of_le_of_ne s.2.1 (Ne.symm hs0)
  have hs1 : s < 1 := hsm.trans (show mid < (1 : unitInterval) by
    change (1 / 2 : ℝ) < 1; norm_num)
  have hcut : D.raw.param s ≠ w.param D.time := by
    intro he
    exact hsm.ne ((D.raw.segment hne).injective (he.trans (raw_mid D).symm))
  have hsource : D.raw.param '' Set.Icc (0 : unitInterval) s ⊆ U := by
    rintro y ⟨u, hu, rfl⟩
    exact hsmall u (hu.2.trans hsε.le)
  exact InitialEndpoint.prepend_ray D ht hJ hS hA hne hspos hs1 (hsm.trans hmc) hcut
    B F hFi (hF0.trans D.raw.start.symm) hFR hFa hsource

end Topo.MarkedSphere.ArcSurgerySideSplit.Initial

namespace Topo.MarkedSphere.ArcSurgerySideSplit
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

/-- The frozen initial crossing prefix, using only existing classical inputs. -/
theorem initialCrossingPrefix_proved (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) : InitialCrossingPrefix := by
  intro β w a D hf _hessential hne
  obtain ⟨s, c, _hs0, hsm, hmc, hc1, hback, hstem, _P, _hm, B, _hsub, _hinside⟩ :=
    Initial.exists_crossing_band D hJ hf hne
  have hband := Initial.finish_initial_band D ht hJ hS hA hne hsm hmc B
  exact ⟨c, hmc, hc1, hback, hstem, hband⟩

end Topo.MarkedSphere.ArcSurgerySideSplit
