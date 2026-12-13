import Topo.PLBigonSurgeryCollar

/-!
# Notches independent of the ambient neighbourhood

The notch neighbourhoods `N0 ∋ s0`, `N1 ∋ s1` of the collar disk can be chosen before the open set
`V ⊇ E` that must contain the collar.  This allows `V` to be chosen to avoid a compact set
determined by the notches.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem exists_notched_collar' (hJ : JordanSchoenflies) {E : Set Space} (P : DiskPatch E)
    {s0 s1 : Space} (hs0 : s0 ∈ frontier E) (hs1 : s1 ∈ frontier E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N0 N1 : Set Space, IsOpen N0 ∧ IsOpen N1 ∧ s0 ∈ N0 ∧ s1 ∈ N1 ∧
      ∀ V : Set Space, IsOpen V → E ⊆ V →
        ∃ D : Set Space, Nonempty (DiskPatch D) ∧ E ⊆ D ∧ D ⊆ V ∧ s0 ∈ frontier D ∧
          s1 ∈ frontier D ∧ D ∩ N0 ⊆ E ∧ D ∩ N1 ⊆ E := by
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
  -- the notch neighbourhoods
  have hnotchN : ∀ (u : GenusTwo.Disk) (s : Space), q.map u = s →
      ∃ N : Set Space, IsOpen N ∧ s ∈ N ∧
        ∀ x : Space, x ∈ interior E' → x ∈ N → ∃ w : GenusTwo.Disk, ‖w.1‖ < 1 ∧ q.map w = x ∧
          ‖w.1 - u.1‖ < δ / 2 := by
    intro u s hus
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
    · intro x hx hxN
      have hxE' : x ∈ E' := interior_subset hx
      refine ⟨q.equiv.symm ⟨x, hxE'⟩, ?_, by simp [DiskArc.Patch.Coordinates.map], ?_⟩
      · apply (q.inside _).mp
        simpa using hx
      · by_contra hnot
        apply hxN
        refine ⟨q.equiv.symm ⟨x, hxE'⟩, not_lt.mp hnot, by simp [DiskArc.Patch.Coordinates.map]⟩
  obtain ⟨N0, hN0, hs0N, hN0w⟩ := hnotchN u0 s0 hu0
  obtain ⟨N1, hN1, hs1N, hN1w⟩ := hnotchN u1 s1 hu1
  refine ⟨N0, N1, hN0, hN1, hs0N, hs1N, ?_⟩
  intro V hV hEV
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
  have hs0M : s0 ∈ Set.range f := hsM u0 s0 (Phi_fixes_left u0.1 u1.1 hu0n hδ η) hu0
  have hs1M : s1 ∈ Set.range f := hsM u1 s1 (Phi_fixes_right u0.1 u1.1 hu1n hδ η) hu1
  refine ⟨D, ⟨PD⟩, hES, hDV, hfrD s0 (P.closed.frontier_subset hs0) hs0M,
    hfrD s1 (P.closed.frontier_subset hs1) hs1M, ?_, ?_⟩
  · rintro x ⟨hxD, hxN⟩
    by_contra hxE
    obtain ⟨w, hwn, hwx, hw0, hlam⟩ := hDout x hxD hxE
    have hxint : x ∈ interior E' := by
      rw [hEint']
      exact hxE
    obtain ⟨w', hw'n, hw'x, hnear⟩ := hN0w x hxint hxN
    have hww : w' = w := q.injective (hw'x.trans hwx.symm)
    rw [hww] at hnear
    have hdir := dir_near hu0n hw0 hnear
    have h1 : lam u0.1 u1.1 δ η (w.1 / (‖w.1‖ : ℂ)) = 1 := by
      unfold lam
      rw [hprof_eq_zero_of_near_left (by linarith)]
      ring
    rw [h1] at hlam
    linarith
  · rintro x ⟨hxD, hxN⟩
    by_contra hxE
    obtain ⟨w, hwn, hwx, hw0, hlam⟩ := hDout x hxD hxE
    have hxint : x ∈ interior E' := by
      rw [hEint']
      exact hxE
    obtain ⟨w', hw'n, hw'x, hnear⟩ := hN1w x hxint hxN
    have hww : w' = w := q.injective (hw'x.trans hwx.symm)
    rw [hww] at hnear
    have hdir := dir_near hu1n hw0 hnear
    have h1 : lam u0.1 u1.1 δ η (w.1 / (‖w.1‖ : ℂ)) = 1 := by
      unfold lam
      rw [hprof_eq_zero_of_near_right (by linarith)]
      ring
    rw [h1] at hlam
    linarith

end Topo.PLBigonSurgery
