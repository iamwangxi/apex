import Topo.PLBigonSurgeryProfile

/-!
# A notched collar disk around a disk patch

For a disk patch `E`, two boundary points `s0, s1` and an open `V ⊇ E`, there is a disk patch
`D` with `E ⊆ D ⊆ V` which coincides with `E` near `s0` and `s1` (so `s0, s1 ∈ frontier D`) and is
a collar of the rest of the frontier.  It is the complement of the explicit embedded disk
`M = chart ∘ Phi` inside the exterior disk of `E`.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem hprof_self (u0 u1 : ℂ) {δ : ℝ} (hδ : 0 < δ) : hprof u0 u1 δ u0 = 0 := by
  unfold hprof
  have : min ‖u0 - u0‖ ‖u0 - u1‖ ≤ 0 := by
    calc min ‖u0 - u0‖ ‖u0 - u1‖ ≤ ‖u0 - u0‖ := min_le_left _ _
      _ = 0 := by simp
  exact max_eq_left (by linarith)

theorem hprof_self' (u0 u1 : ℂ) {δ : ℝ} (hδ : 0 < δ) : hprof u0 u1 δ u1 = 0 := by
  unfold hprof
  have : min ‖u1 - u0‖ ‖u1 - u1‖ ≤ 0 := by
    calc min ‖u1 - u0‖ ‖u1 - u1‖ ≤ ‖u1 - u1‖ := min_le_right _ _
      _ = 0 := by simp
  exact max_eq_left (by linarith)

theorem hprof_eq_zero_of_near_left {u0 u1 : ℂ} {δ : ℝ} {z : ℂ} (h : ‖z - u0‖ < δ) :
    hprof u0 u1 δ z = 0 := by
  unfold hprof
  have : min ‖z - u0‖ ‖z - u1‖ - δ ≤ 0 := by
    have := min_le_left ‖z - u0‖ ‖z - u1‖
    linarith
  exact max_eq_left this

theorem hprof_eq_zero_of_near_right {u0 u1 : ℂ} {δ : ℝ} {z : ℂ} (h : ‖z - u1‖ < δ) :
    hprof u0 u1 δ z = 0 := by
  unfold hprof
  have : min ‖z - u0‖ ‖z - u1‖ - δ ≤ 0 := by
    have := min_le_right ‖z - u0‖ ‖z - u1‖
    linarith
  exact max_eq_left this

theorem lam_ge {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) {z : ℂ}
    (hz : ‖z‖ = 1) : 1 - 2 * η ≤ lam u0 u1 δ η z := by
  unfold lam
  have := hprof_le (u1 := u1) h0 hδ hz
  nlinarith

/-- A direction close to `u0` when the point is close to `u0`. -/
theorem dir_near {u0 w : ℂ} (h0 : ‖u0‖ = 1) (hw : w ≠ 0) {ε : ℝ} (h : ‖w - u0‖ < ε) :
    ‖w / (‖w‖ : ℂ) - u0‖ < 2 * ε := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hwC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hwn.ne'
  have h1 : ‖w / (‖w‖ : ℂ) - w‖ = |1 - ‖w‖| := by
    have : w / (‖w‖ : ℂ) - w = ((1 / ‖w‖ - 1 : ℝ) : ℂ) * w := by
      push_cast
      field_simp
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : |1 / ‖w‖ - 1| * ‖w‖ = |1 - ‖w‖| := by
      rw [← abs_of_pos hwn, ← abs_mul, abs_of_pos hwn]
      congr 1
      field_simp
    exact this
  have h2 : |1 - ‖w‖| ≤ ‖w - u0‖ := by
    have : |‖u0‖ - ‖w‖| ≤ ‖u0 - w‖ := abs_norm_sub_norm_le u0 w
    rw [h0] at this
    rwa [norm_sub_rev] at this
  calc ‖w / (‖w‖ : ℂ) - u0‖ ≤ ‖w / (‖w‖ : ℂ) - w‖ + ‖w - u0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖w - u0‖ + ‖w - u0‖ := by rw [h1]; linarith
    _ < 2 * ε := by linarith

theorem exists_collar_radius {E' : Set Space} (q : DiskArc.Patch.Coordinates E') {V : Set Space}
    (hV : IsOpen V) (hfr : frontier E' ⊆ V) :
    ∃ r : ℝ, r < 1 ∧ ∀ w : GenusTwo.Disk, r ≤ ‖w.1‖ → q.map w ∈ V := by
  let B : Set GenusTwo.Disk := {w | q.map w ∈ Vᶜ}
  have hB : IsClosed B := hV.isClosed_compl.preimage q.map.continuous
  by_cases hne : B.Nonempty
  · obtain ⟨w0, hw0, hmax⟩ := hB.isCompact.exists_isMaxOn hne
      (continuous_norm.comp continuous_subtype_val).continuousOn
    have hle : ‖w0.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w0.2
    have hlt : ‖w0.1‖ < 1 := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have : q.map w0 ∈ frontier E' := (q.boundary w0).mpr heq
      exact hw0 (hfr this)
    refine ⟨(‖w0.1‖ + 1) / 2, by linarith, ?_⟩
    intro w hw
    by_contra hmem
    have hwB : w ∈ B := hmem
    have h2 : ‖w.1‖ ≤ ‖w0.1‖ := hmax hwB
    linarith
  · refine ⟨0, by norm_num, ?_⟩
    intro w _
    by_contra hmem
    exact hne ⟨w, hmem⟩

/-- `Phi` as a self-map of the closed unit disk. -/
def PhiDisk (u0 u1 : ℂ) (h0 : ‖u0‖ = 1) (δ η : ℝ) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) :
    C(GenusTwo.Disk, GenusTwo.Disk) where
  toFun z := dpt (Phi u0 u1 δ η z.1)
    ((Phi_norm_le (u1 := u1) h0 hδ hη0 hη z.1).trans (mem_closedBall_zero_iff.mp z.2))
  continuous_toFun :=
    Continuous.subtype_mk ((Phi_continuous (u1 := u1) h0 hδ hη0 hη).comp continuous_subtype_val) _

theorem PhiDisk_val (u0 u1 : ℂ) (h0 : ‖u0‖ = 1) (δ η : ℝ) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) (z : GenusTwo.Disk) :
    (PhiDisk u0 u1 h0 δ η hδ hη0 hη z).1 = Phi u0 u1 δ η z.1 := rfl

theorem PhiDisk_injective (u0 u1 : ℂ) (h0 : ‖u0‖ = 1) (δ η : ℝ) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) : Function.Injective (PhiDisk u0 u1 h0 δ η hδ hη0 hη) := by
  intro z w h
  apply Subtype.ext
  exact Phi_injective (u1 := u1) h0 hδ hη0 hη (congrArg Subtype.val h)

theorem Phi_fixes_left (u0 u1 : ℂ) (h0 : ‖u0‖ = 1) {δ : ℝ} (hδ : 0 < δ) (η : ℝ) :
    Phi u0 u1 δ η u0 = u0 := by
  unfold Phi lam
  rw [h0, Complex.ofReal_one, div_one, hprof_self u0 u1 hδ]
  simp

theorem Phi_fixes_right (u0 u1 : ℂ) (h1 : ‖u1‖ = 1) {δ : ℝ} (hδ : 0 < δ) (η : ℝ) :
    Phi u0 u1 δ η u1 = u1 := by
  unfold Phi lam
  rw [h1, Complex.ofReal_one, div_one, hprof_self' u0 u1 hδ]
  simp

theorem exists_notched_collar (hJ : JordanSchoenflies) {E : Set Space} (P : DiskPatch E)
    {s0 s1 : Space} (hs0 : s0 ∈ frontier E) (hs1 : s1 ∈ frontier E) {V : Set Space}
    (hV : IsOpen V) (hEV : E ⊆ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : Set Space, Nonempty (DiskPatch D) ∧ E ⊆ D ∧ D ⊆ V ∧ s0 ∈ frontier D ∧
      s1 ∈ frontier D ∧ ∃ N0 N1 : Set Space, IsOpen N0 ∧ IsOpen N1 ∧ s0 ∈ N0 ∧ s1 ∈ N1 ∧
        D ∩ N0 ⊆ E ∧ D ∩ N1 ⊆ E := by
  obtain ⟨E', ⟨P'⟩, hE', hEint', hEfr'⟩ := exists_complement_patch hJ P
  let q := DiskArc.Patch.patchCoordinates P'
  have hpre : ∀ s : Space, s ∈ frontier E → ∃ u : GenusTwo.Disk, ‖u.1‖ = 1 ∧ q.map u = s := by
    intro s hs
    have hsE' : s ∈ frontier E' := by
      rw [hEfr']
      exact hs
    have hsmem : s ∈ E' := P'.closed.frontier_subset hsE'
    refine ⟨q.equiv.symm ⟨s, hsmem⟩, ?_, ?_⟩
    · apply (q.boundary _).mp
      simpa using hsE'
    · simp [DiskArc.Patch.Coordinates.map]
  obtain ⟨u0, hu0n, hu0⟩ := hpre s0 hs0
  obtain ⟨u1, hu1n, hu1⟩ := hpre s1 hs1
  have hfrV : frontier E' ⊆ V := by
    rw [hEfr']
    exact fun x hx ↦ hEV (P.closed.frontier_subset hx)
  obtain ⟨r, hr1, hrV⟩ := exists_collar_radius q hV hfrV
  set η : ℝ := min (1 / 4) ((1 - r) / 2) with hη
  have hη0 : 0 ≤ η := le_min (by norm_num) (by linarith)
  have hη1 : η ≤ 1 / 4 := min_le_left _ _
  have hη2 : 2 * η ≤ 1 - r := by
    have := min_le_right (1 / 4 : ℝ) ((1 - r) / 2)
    linarith
  let Φ := PhiDisk u0.1 u1.1 hu0n δ η hδ.le hη0 hη1
  let f : C(GenusTwo.Disk, Space) := q.map.comp Φ
  have hfinj : Function.Injective f :=
    q.injective.comp (PhiDisk_injective u0.1 u1.1 hu0n δ η hδ.le hη0 hη1)
  obtain ⟨⟨PM⟩, hMint, hMfr⟩ := diskPatch_of_embedding hJ f hfinj
  obtain ⟨D, ⟨PD⟩, hD, hDint, hDfr⟩ := exists_complement_patch hJ PM
  have hmemM : ∀ w : GenusTwo.Disk, q.map w ∈ interior (Set.range f) ↔
      ∃ z : ℂ, ‖z‖ < 1 ∧ Phi u0.1 u1.1 δ η z = w.1 := by
    intro w
    rw [hMint]
    constructor
    · rintro ⟨z, hz, hzw⟩
      have : Φ z = w := q.injective hzw
      exact ⟨z.1, hz, congrArg Subtype.val this⟩
    · rintro ⟨z, hz, hzw⟩
      have hzmem : z ∈ Metric.closedBall (0 : ℂ) 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hz.le
      refine ⟨⟨z, hzmem⟩, hz, ?_⟩
      change q.map (Φ ⟨z, hzmem⟩) = q.map w
      congr 1
      exact Subtype.ext hzw
  have hEmem : ∀ x : Space, x ∈ interior E' → ∃ w : GenusTwo.Disk, ‖w.1‖ < 1 ∧ q.map w = x := by
    intro x hx
    have hxE' : x ∈ E' := interior_subset hx
    refine ⟨q.equiv.symm ⟨x, hxE'⟩, ?_, by simp [DiskArc.Patch.Coordinates.map]⟩
    apply (q.inside _).mp
    simpa using hx
  have hES : E ⊆ D := by
    intro x hx
    rw [hD]
    intro hxint
    rw [hMint] at hxint
    obtain ⟨z, hz, hzx⟩ := hxint
    have hlt : ‖(Φ z).1‖ < 1 :=
      lt_of_le_of_lt (Phi_norm_le (u1 := u1.1) hu0n hδ.le hη0 hη1 z.1) hz
    have hin : q.map (Φ z) ∈ interior E' := (q.inside _).mpr hlt
    rw [hEint'] at hin
    exact hin (by
      have : q.map (Φ z) = x := hzx
      rw [this]
      exact hx)
  -- points of `D` outside `E` and their chart coordinates
  have hDout : ∀ x ∈ D, x ∉ E → ∃ w : GenusTwo.Disk, ‖w.1‖ < 1 ∧ q.map w = x ∧ w.1 ≠ 0 ∧
      lam u0.1 u1.1 δ η (w.1 / (‖w.1‖ : ℂ)) ≤ ‖w.1‖ := by
    intro x hxD hxE
    have hxint : x ∈ interior E' := by
      rw [hEint']
      exact hxE
    obtain ⟨w, hwn, hwx⟩ := hEmem x hxint
    have hxM : x ∉ interior (Set.range f) := by
      rw [hD] at hxD
      exact hxD
    have hxM' := hxM
    rw [← hwx, hmemM] at hxM'
    have hw0 : w.1 ≠ 0 := by
      intro h0
      exact hxM' ⟨0, by simp, by simp [Phi, h0]⟩
    refine ⟨w, hwn, hwx, hw0, ?_⟩
    by_contra hlt
    exact hxM' ((Phi_open_image (u1 := u1.1) hu0n hδ.le hη0 hη1 hw0).mpr (not_le.mp hlt))
  have hDV : D ⊆ V := by
    intro x hxD
    by_cases hxE : x ∈ E
    · exact hEV hxE
    · obtain ⟨w, hwn, hwx, hw0, hlam⟩ := hDout x hxD hxE
      have hge := lam_ge (u1 := u1.1) hu0n hδ.le hη0 (dir_norm hw0)
      rw [← hwx]
      exact hrV w (by linarith)
  -- the frontier points
  have hsM : ∀ (u : GenusTwo.Disk) (s : Space), Phi u0.1 u1.1 δ η u.1 = u.1 → q.map u = s →
      s ∈ Set.range f := by
    intro u s hu hus
    refine ⟨u, ?_⟩
    change q.map (Φ u) = s
    have : Φ u = u := Subtype.ext hu
    rw [this]
    exact hus
  have hfrD : ∀ s : Space, s ∈ E → s ∈ Set.range f → s ∈ frontier D := by
    intro s hsE hsM
    have hsD : s ∈ D := hES hsE
    rw [PD.closed.frontier_eq]
    refine ⟨hsD, ?_⟩
    rw [hDint]
    exact fun h ↦ h hsM
  -- the notches
  have hnotch : ∀ (u : GenusTwo.Disk) (s : Space), ‖u.1‖ = 1 → q.map u = s →
      (∀ w : GenusTwo.Disk, w.1 ≠ 0 → ‖w.1 - u.1‖ < δ / 2 → ‖w.1‖ < 1 →
        lam u0.1 u1.1 δ η (w.1 / (‖w.1‖ : ℂ)) = 1) →
      ∃ N : Set Space, IsOpen N ∧ s ∈ N ∧ D ∩ N ⊆ E := by
    intro u s hun hus hlam1
    let K : Set GenusTwo.Disk := {w | δ / 2 ≤ ‖w.1 - u.1‖}
    have hK : IsClosed K := isClosed_le continuous_const
      ((continuous_norm.comp (continuous_subtype_val.sub continuous_const)))
    have hKc : IsCompact (q.map '' K) := (hK.isCompact).image q.map.continuous
    refine ⟨(q.map '' K)ᶜ, hKc.isClosed.isOpen_compl, ?_, ?_⟩
    · rintro ⟨w, hw, hws⟩
      have : w = u := q.injective (hws.trans hus.symm)
      rw [this] at hw
      simp only [K, Set.mem_ofPred_eq, sub_self, norm_zero] at hw
      linarith
    · rintro x ⟨hxD, hxN⟩
      by_contra hxE
      obtain ⟨w, hwn, hwx, hw0, hlam⟩ := hDout x hxD hxE
      have hnear : ‖w.1 - u.1‖ < δ / 2 := by
        by_contra hnot
        exact hxN ⟨w, not_lt.mp hnot, hwx⟩
      have h1 := hlam1 w hw0 hnear hwn
      rw [h1] at hlam
      linarith
  obtain ⟨N0, hN0, hs0N, hDN0⟩ := hnotch u0 s0 hu0n hu0 (by
    intro w hw0 hnear hwn
    have hdir := dir_near hu0n hw0 hnear
    unfold lam
    rw [hprof_eq_zero_of_near_left (by linarith)]
    ring)
  obtain ⟨N1, hN1, hs1N, hDN1⟩ := hnotch u1 s1 hu1n hu1 (by
    intro w hw0 hnear hwn
    have hdir := dir_near hu1n hw0 hnear
    unfold lam
    rw [hprof_eq_zero_of_near_right (by linarith)]
    ring)
  have hs0M : s0 ∈ Set.range f := hsM u0 s0 (Phi_fixes_left u0.1 u1.1 hu0n hδ η) hu0
  have hs1M : s1 ∈ Set.range f := hsM u1 s1 (Phi_fixes_right u0.1 u1.1 hu1n hδ η) hu1
  exact ⟨D, ⟨PD⟩, hES, hDV, hfrD s0 (P.closed.frontier_subset hs0) hs0M,
    hfrD s1 (P.closed.frontier_subset hs1) hs1M, N0, N1, hN0, hN1, hs0N, hs1N, hDN0, hDN1⟩

end Topo.PLBigonSurgery
