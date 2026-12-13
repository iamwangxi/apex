import Topo.PLBigonSurgerySpectatorRadialProfile

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem profile_collar (hJ : JordanSchoenflies) {E E' : Set Space}
    (P : DiskPatch E) (P' : DiskPatch E')
    (hEint' : interior E' = Eᶜ) (hEfr' : frontier E' = frontier E)
    {l : ℂ → ℝ} (hc : Continuous l)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) :
    ∃ (D : Set Space) (PD : DiskPatch D), E ⊆ D ∧
      (∀ x ∈ D, x ∉ E → ∃ w : GenusTwo.Disk,
        ‖w.1‖ < 1 ∧ (DiskArc.Patch.patchCoordinates P').map w = x ∧ w.1 ≠ 0 ∧
          l (w.1 / (‖w.1‖ : ℂ)) ≤ ‖w.1‖) ∧
      (∀ u : GenusTwo.Disk, ‖u.1‖ = 1 → l u.1 = 1 →
        (DiskArc.Patch.patchCoordinates P').map u ∈ frontier D) ∧
      (∀ u : GenusTwo.Disk, ‖u.1‖ = 1 → l u.1 < 1 →
        (DiskArc.Patch.patchCoordinates P').map u ∈ interior D) ∧
      (∀ u : GenusTwo.Disk, ‖u.1‖ = 1 →
        (DiskArc.Patch.patchCoordinates P').map (radialDisk l hc hl hu u) ∈ frontier D) := by
  let q := DiskArc.Patch.patchCoordinates P'
  let Φ := radialDisk l hc hl hu
  let f : C(GenusTwo.Disk, Space) := q.map.comp Φ
  have hfinj : Function.Injective f := q.injective.comp (radialDisk_injective l hc hl hu)
  obtain ⟨⟨PM⟩, hMint, hMfr⟩ := diskPatch_of_embedding hJ f hfinj
  obtain ⟨D, ⟨PD⟩, hD, hDint, hDfr⟩ := exists_complement_patch hJ PM
  have hmemM : ∀ w : GenusTwo.Disk, q.map w ∈ interior (Set.range f) ↔
      ∃ z : ℂ, ‖z‖ < 1 ∧ radial l z = w.1 := by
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
      lt_of_le_of_lt (radial_norm_le hl hu z.1) hz
    have hin : q.map (Φ z) ∈ interior E' := (q.inside _).mpr hlt
    rw [hEint'] at hin
    exact hin (by
      have : q.map (Φ z) = x := hzx
      rw [this]
      exact hx)
  -- points of `D` outside `E` and their chart coordinates
  have hDout : ∀ x ∈ D, x ∉ E → ∃ w : GenusTwo.Disk, ‖w.1‖ < 1 ∧ q.map w = x ∧ w.1 ≠ 0 ∧
      l (w.1 / (‖w.1‖ : ℂ)) ≤ ‖w.1‖ := by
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
      exact hxM' ⟨0, by simp, by simp [radial, h0]⟩
    refine ⟨w, hwn, hwx, hw0, ?_⟩
    by_contra hlt
    exact hxM' ((radial_open_image hl hw0).mpr (not_le.mp hlt))
  have hboundary : ∀ u : GenusTwo.Disk, ‖u.1‖ = 1 → q.map (Φ u) ∈ frontier D := by
    intro u hun
    rw [hDfr, hMfr]
    exact ⟨u, hun, rfl⟩
  refine ⟨D, PD, hES, hDout, ?_, ?_, hboundary⟩
  · intro u hun hlu
    have hfix : Φ u = u := by
      apply Subtype.ext
      change radial l u.1 = u.1
      simp only [radial, hun, Complex.ofReal_one, div_one, hlu, one_smul]
    simpa only [hfix] using hboundary u hun
  · intro u hun hlu
    rw [hDint]
    rintro ⟨z, hzu⟩
    have heq : radial l z.1 = u.1 := congrArg Subtype.val (q.injective hzu)
    have hu0 : u.1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hun
      norm_num at hun
    have hclosed := (radial_closed_image hl hu0).mp
      ⟨z.1, mem_closedBall_zero_iff.mp z.2, heq⟩
    rw [hun, Complex.ofReal_one, div_one] at hclosed
    exact (not_le.mpr hlu) hclosed

end Topo.PLBigonSurgery.G2
