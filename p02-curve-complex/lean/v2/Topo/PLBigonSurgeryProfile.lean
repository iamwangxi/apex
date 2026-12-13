import Topo.PLBigonSurgeryEmbeddedDisk

/-!
# A radial profile embedding of the closed unit disk

For two points `u0, u1` and parameters `δ, η`, the map `Φ z = lam (z / ‖z‖) • z` rescales every ray
by the profile `lam u = 1 - η * max 0 (min ‖u - u0‖ ‖u - u1‖ - δ)`.  It is a continuous injection
of the closed disk that fixes the rays near `u0, u1` and pulls the boundary in by at most `2 η`
elsewhere.  Its image is exactly `{w : ‖w‖ ≤ lam (w / ‖w‖)}`.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery

def hprof (u0 u1 : ℂ) (δ : ℝ) (z : ℂ) : ℝ := max 0 (min ‖z - u0‖ ‖z - u1‖ - δ)

def lam (u0 u1 : ℂ) (δ η : ℝ) (z : ℂ) : ℝ := 1 - η * hprof u0 u1 δ z

/-- The radial rescaling (note `0 / 0 = 0`, so `Phi 0 = 0`). -/
def Phi (u0 u1 : ℂ) (δ η : ℝ) (z : ℂ) : ℂ := lam u0 u1 δ η (z / (‖z‖ : ℂ)) • z

theorem hprof_nonneg (u0 u1 : ℂ) (δ : ℝ) (z : ℂ) : 0 ≤ hprof u0 u1 δ z := le_max_left _ _

theorem hprof_le {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) {z : ℂ} (hz : ‖z‖ = 1) :
    hprof u0 u1 δ z ≤ 2 := by
  unfold hprof
  apply max_le (by norm_num)
  have : ‖z - u0‖ ≤ 2 := by
    calc ‖z - u0‖ ≤ ‖z‖ + ‖u0‖ := norm_sub_le _ _
      _ = 2 := by rw [hz, h0]; norm_num
  linarith [min_le_left ‖z - u0‖ ‖z - u1‖]

theorem lam_pos {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4)
    {z : ℂ} (hz : ‖z‖ = 1) : 1 / 2 ≤ lam u0 u1 δ η z := by
  unfold lam
  have := hprof_le (u1 := u1) h0 hδ hz
  nlinarith [hprof_nonneg u0 u1 δ z]

theorem lam_le_one {u0 u1 : ℂ} {δ η : ℝ} (hη0 : 0 ≤ η) (z : ℂ) : lam u0 u1 δ η z ≤ 1 := by
  unfold lam
  nlinarith [hprof_nonneg u0 u1 δ z]

theorem hprof_continuous (u0 u1 : ℂ) (δ : ℝ) : Continuous (hprof u0 u1 δ) := by
  unfold hprof
  exact continuous_const.max (((continuous_norm.comp (continuous_id.sub continuous_const)).min
    (continuous_norm.comp (continuous_id.sub continuous_const))).sub continuous_const)

theorem lam_continuous (u0 u1 : ℂ) (δ η : ℝ) : Continuous (lam u0 u1 δ η) := by
  unfold lam
  exact continuous_const.sub (continuous_const.mul (hprof_continuous u0 u1 δ))

theorem dir_norm {z : ℂ} (hz : z ≠ 0) : ‖z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, Complex.norm_real, norm_norm]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem Phi_norm {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) (z : ℂ) :
    ‖Phi u0 u1 δ η z‖ = lam u0 u1 δ η (z / (‖z‖ : ℂ)) * ‖z‖ := by
  by_cases hz : z = 0
  · subst hz
    simp [Phi]
  · unfold Phi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg]
    have := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hz)
    linarith

theorem Phi_norm_le {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) (z : ℂ) : ‖Phi u0 u1 δ η z‖ ≤ ‖z‖ := by
  rw [Phi_norm h0 hδ hη0 hη]
  by_cases hz : z = 0
  · subst hz
    simp
  · exact mul_le_of_le_one_left (norm_nonneg _) (lam_le_one hη0 _)

theorem Phi_continuous {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) : Continuous (Phi u0 u1 δ η) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have hz0 : Phi u0 u1 δ η 0 = 0 := by simp [Phi]
    rw [ContinuousAt, hz0]
    refine squeeze_zero_norm (fun w ↦ Phi_norm_le h0 hδ hη0 hη w) ?_
    have := (continuous_norm (E := ℂ)).tendsto (0 : ℂ)
    simpa using this
  · have hdir : ContinuousAt (fun w : ℂ ↦ w / (‖w‖ : ℂ)) z :=
      continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
        (by simpa using hz)
    exact ((lam_continuous u0 u1 δ η).continuousAt.comp hdir).smul continuousAt_id

theorem Phi_injective {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) : Function.Injective (Phi u0 u1 δ η) := by
  intro z w h
  by_cases hz : z = 0
  · subst hz
    by_cases hw : w = 0
    · exact hw.symm
    · exfalso
      have hlam := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hw)
      have : Phi u0 u1 δ η w = 0 := h.symm.trans (by simp [Phi])
      have hn := Phi_norm (u1 := u1) h0 hδ hη0 hη w
      rw [this, norm_zero] at hn
      have : 0 < ‖w‖ := norm_pos_iff.mpr hw
      nlinarith
  · by_cases hw : w = 0
    · subst hw
      exfalso
      have hlam := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hz)
      have : Phi u0 u1 δ η z = 0 := h.trans (by simp [Phi])
      have hn := Phi_norm (u1 := u1) h0 hδ hη0 hη z
      rw [this, norm_zero] at hn
      have : 0 < ‖z‖ := norm_pos_iff.mpr hz
      nlinarith
    · -- both nonzero
      have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
      have hwC : ((‖w‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
      have hlz := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hz)
      have hlw := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hw)
      set a := lam u0 u1 δ η (z / (‖z‖ : ℂ)) with ha
      set b := lam u0 u1 δ η (w / (‖w‖ : ℂ)) with hb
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

theorem dir_smul {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : z ≠ 0) :
    (c • z) / (‖c • z‖ : ℂ) = z / (‖z‖ : ℂ) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hzC : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzn.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

/-- Image of the open disk under `Phi`, in terms of the profile. -/
theorem Phi_open_image {u0 u1 : ℂ} (h0 : ‖u0‖ = 1) {δ η : ℝ} (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hη : η ≤ 1 / 4) {w : ℂ} (hw : w ≠ 0) :
    (∃ z : ℂ, ‖z‖ < 1 ∧ Phi u0 u1 δ η z = w) ↔ ‖w‖ < lam u0 u1 δ η (w / (‖w‖ : ℂ)) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hw (by simp [Phi])
    have hl := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hz0)
    have hpos : 0 < lam u0 u1 δ η (z / (‖z‖ : ℂ)) := by linarith
    have hdir : (Phi u0 u1 δ η z) / (‖Phi u0 u1 δ η z‖ : ℂ) = z / (‖z‖ : ℂ) := by
      unfold Phi
      exact dir_smul hpos hz0
    rw [hdir, Phi_norm (u1 := u1) h0 hδ hη0 hη z]
    have : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    nlinarith
  · intro hlt
    have hl := lam_pos (u1 := u1) h0 hδ hη0 hη (dir_norm hw)
    have hpos : 0 < lam u0 u1 δ η (w / (‖w‖ : ℂ)) := by linarith
    refine ⟨(1 / lam u0 u1 δ η (w / (‖w‖ : ℂ))) • w, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [one_div, inv_mul_lt_iff₀ hpos]
      linarith
    · have hw0 : (1 / lam u0 u1 δ η (w / (‖w‖ : ℂ))) • w ≠ 0 := by
        apply smul_ne_zero (by positivity) hw
      have hdir := dir_smul (one_div_pos.mpr hpos) hw
      unfold Phi
      rw [hdir, smul_smul, mul_one_div_cancel hpos.ne', one_smul]

end Topo.PLBigonSurgery
