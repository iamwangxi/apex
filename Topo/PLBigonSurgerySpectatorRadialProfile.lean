import Topo.PLBigonSurgerySpectatorIntervals

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2

def radial (l : ℂ → ℝ) (z : ℂ) : ℂ := l (z / (‖z‖ : ℂ)) • z

theorem radial_norm {l : ℂ → ℝ} (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (z : ℂ) : ‖radial l z‖ = l (z / (‖z‖ : ℂ)) * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp [radial]
  · unfold radial
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    have := hl _ (dir_norm hz)
    linarith

theorem radial_norm_le {l : ℂ → ℝ} (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) (z : ℂ) : ‖radial l z‖ ≤ ‖z‖ := by
  rw [radial_norm hl]
  by_cases hz : z = 0
  · subst hz; simp
  · exact mul_le_of_le_one_left (norm_nonneg _) (hu _ (dir_norm hz))

theorem radial_continuous {l : ℂ → ℝ} (hc : Continuous l)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) : Continuous (radial l) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hz0 : radial l 0 = 0 := by simp [radial]
    rw [ContinuousAt, hz0]
    refine squeeze_zero_norm (fun w ↦ radial_norm_le hl hu w) ?_
    have := (continuous_norm (E := ℂ)).tendsto (0 : ℂ)
    simpa using this
  · have hdir : ContinuousAt (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z :=
      continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (by simpa using hz)
    exact ((hc).continuousAt.comp hdir).smul continuousAt_id

theorem radial_injective {l : ℂ → ℝ} (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u) :
    Function.Injective (radial l) := by
  intro z w h
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0
    · exact hw.symm
    · exfalso
      have hlam := hl _ (dir_norm hw)
      have : radial l w = 0 := h.symm.trans (by simp [radial])
      have hn := radial_norm hl w
      rw [this, norm_zero] at hn
      have : 0 < ‖w‖ := norm_pos_iff.mpr hw
      nlinarith
  · by_cases hw : w = 0
    · subst hw
      exfalso
      have hlam := hl _ (dir_norm hz)
      have : radial l z = 0 := h.trans (by simp [radial])
      have hn := radial_norm hl z
      rw [this, norm_zero] at hn
      have : 0 < ‖z‖ := norm_pos_iff.mpr hz
      nlinarith
    · -- both nonzero
      have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
      have hwC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
      have hlz := hl _ (dir_norm hz)
      have hlw := hl _ (dir_norm hw)
      set a := l (z / (‖z‖ : ℂ)) with ha
      set b := l (w / (‖w‖ : ℂ)) with hb
      have h' : a • z = b • w := h
      -- the directions agree
      have hdir : z / (‖z‖ : ℂ) = w / (‖w‖ : ℂ) := by
        have hn : a * ‖z‖ = b * ‖w‖ := by
          have := congrArg norm h'
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (by linarith), abs_of_pos (by linarith)] at this
          exact this
        have hz2 : z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) := by
          field_simp
        have hw2 : w = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) := by
          field_simp
        have hzC : (a : ℂ) * ‖z‖ * (z / (‖z‖ : ℂ)) = (b : ℂ) * ‖w‖ * (w / (‖w‖ : ℂ)) := by
          have h2 : (a : ℂ) • z = (b : ℂ) • w := by
            simpa [Complex.real_smul] using h'
          simp only [smul_eq_mul] at h2
          calc (a : ℂ) * ‖z‖ * (z / (‖z‖ : ℂ)) = (a : ℂ) * ((‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) := by
                ring
            _ = (a : ℂ) * z := by rw [← hz2]
            _ = (b : ℂ) * w := h2
            _ = (b : ℂ) * ((‖w‖ : ℂ) * (w / (‖w‖ : ℂ))) := by rw [← hw2]
            _ = (b : ℂ) * ‖w‖ * (w / (‖w‖ : ℂ)) := by ring
        have hab : ((a * ‖z‖ : ℝ) : ℂ) = ((b * ‖w‖ : ℝ) : ℂ) := by rw [hn]
        have hne : ((a * ‖z‖ : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos (by linarith) hz').ne'
        push_cast at hab hne
        rw [← hab] at hzC
        exact mul_left_cancel₀ hne (by rw [hzC])
      rw [hdir] at ha
      have hab : a = b := by rw [ha, hb]
      have hn : a * ‖z‖ = a * ‖w‖ := by
        have := congrArg norm h'
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by linarith), abs_of_pos (by linarith), ← hab] at this
        exact this
      have hnorm : ‖z‖ = ‖w‖ := mul_left_cancel₀ (by linarith : a ≠ 0) hn
      have hz2 : z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) := by field_simp
      have hw2 : w = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) := by field_simp
      calc z = (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) := hz2
        _ = (‖w‖ : ℂ) * (w / (‖w‖ : ℂ)) := by rw [hdir, hnorm]
        _ = w := hw2.symm

theorem radial_open_image {l : ℂ → ℝ} (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    {w : ℂ} (hw : w ≠ 0) :
    (∃ z : ℂ, ‖z‖ < 1 ∧ radial l z = w) ↔ ‖w‖ < l (w / (‖w‖ : ℂ)) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hw (by simp [radial])
    have hlow := hl _ (dir_norm hz0)
    have hpos : 0 < l (z / (‖z‖ : ℂ)) := by linarith
    have hdir : (radial l z) / (‖radial l z‖ : ℂ) = z / (‖z‖ : ℂ) := by
      unfold radial
      exact dir_smul hpos hz0
    rw [hdir, radial_norm hl z]
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    nlinarith
  · intro hlt
    have hlow := hl _ (dir_norm hw)
    have hpos : 0 < l (w / (‖w‖ : ℂ)) := by linarith
    refine ⟨(1 / l (w / (‖w‖ : ℂ))) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [one_div, inv_mul_lt_iff₀ hpos]
      linarith
    · have hw0 : (1 / l (w / (‖w‖ : ℂ))) • w ≠ 0 := by
        apply smul_ne_zero (by positivity) hw
      have hdir := dir_smul (one_div_pos.mpr hpos) hw
      unfold radial
      rw [hdir, smul_smul, mul_one_div_cancel hpos.ne', one_smul]

theorem radial_closed_image {l : ℂ → ℝ} (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    {w : ℂ} (hw : w ≠ 0) :
    (∃ z : ℂ, ‖z‖ ≤ 1 ∧ radial l z = w) ↔ ‖w‖ ≤ l (w / (‖w‖ : ℂ)) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hw (by simp [radial])
    have hlow := hl _ (dir_norm hz0)
    have hpos : 0 < l (z / (‖z‖ : ℂ)) := by linarith
    have hdir : (radial l z) / (‖radial l z‖ : ℂ) = z / (‖z‖ : ℂ) := by
      unfold radial
      exact dir_smul hpos hz0
    rw [hdir, radial_norm hl z]
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    nlinarith
  · intro hlt
    have hlow := hl _ (dir_norm hw)
    have hpos : 0 < l (w / (‖w‖ : ℂ)) := by linarith
    refine ⟨(1 / l (w / (‖w‖ : ℂ))) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [one_div, inv_mul_le_iff₀ hpos]
      linarith
    · have hw0 : (1 / l (w / (‖w‖ : ℂ))) • w ≠ 0 := by
        apply smul_ne_zero (by positivity) hw
      have hdir := dir_smul (one_div_pos.mpr hpos) hw
      unfold radial
      rw [hdir, smul_smul, mul_one_div_cancel hpos.ne', one_smul]

def radialDisk (l : ℂ → ℝ) (hc : Continuous l)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) : C(GenusTwo.Disk, GenusTwo.Disk) where
  toFun z := dpt (radial l z.1)
    ((radial_norm_le hl hu z.1).trans (mem_closedBall_zero_iff.mp z.2))
  continuous_toFun :=
    Continuous.subtype_mk ((radial_continuous hc hl hu).comp continuous_subtype_val) _

theorem radialDisk_val (l : ℂ → ℝ) (hc : Continuous l)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) (z : GenusTwo.Disk) :
    (radialDisk l hc hl hu z).1 = radial l z.1 := rfl

theorem radialDisk_injective (l : ℂ → ℝ) (hc : Continuous l)
    (hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u)
    (hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1) :
    Function.Injective (radialDisk l hc hl hu) := by
  intro z w h
  apply Subtype.ext
  exact radial_injective hl (congrArg Subtype.val h)

end Topo.PLBigonSurgery.G2
