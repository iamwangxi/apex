import Topo.ArcSurgeryConnection

/-! An explicit embedded half disk. No window existence input is used. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

def cap (z : ℂ) : ℝ := Real.sqrt (1 - z.re ^ 2)

theorem norm_sq_coordinates (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem cap_bounds (z : GenusTwo.Disk) :
    0 ≤ cap z.1 ∧ (cap z.1) ^ 2 = 1 - z.1.re ^ 2 ∧
      -cap z.1 ≤ z.1.im ∧ z.1.im ≤ cap z.1 := by
  have hz : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
  have hn := norm_sq_coordinates z.1
  have hr : 0 ≤ 1 - z.1.re ^ 2 := by
    nlinarith [sq_nonneg z.1.im, norm_nonneg z.1]
  have hc0 : 0 ≤ cap z.1 := Real.sqrt_nonneg _
  have hc2 : (cap z.1) ^ 2 = 1 - z.1.re ^ 2 := Real.sq_sqrt hr
  exact ⟨hc0, hc2, by nlinarith [norm_nonneg z.1], by nlinarith [norm_nonneg z.1]⟩

def foldComplex (z : ℂ) : ℂ :=
  (z.re : ℂ) + (((z.im + cap z) / 2 : ℝ) : ℂ) * Complex.I

@[simp] theorem foldComplex_re (z : ℂ) : (foldComplex z).re = z.re := by
  simp [foldComplex]

@[simp] theorem foldComplex_im (z : ℂ) : (foldComplex z).im = (z.im + cap z) / 2 := by
  simp [foldComplex]

theorem fold_bounds (z : GenusTwo.Disk) :
    ‖foldComplex z.1‖ ≤ 1 ∧ 0 ≤ (foldComplex z.1).im := by
  obtain ⟨hc0, hc2, hlo, hhi⟩ := cap_bounds z
  have hn := norm_sq_coordinates (foldComplex z.1)
  rw [foldComplex_re, foldComplex_im] at hn
  constructor
  · have ht : (z.1.im + cap z.1) / 2 ≤ cap z.1 := by linarith
    have ht0 : 0 ≤ (z.1.im + cap z.1) / 2 := by linarith
    nlinarith [norm_nonneg (foldComplex z.1)]
  · rw [foldComplex_im]
    linarith

def foldDisk : C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun z ↦ ⟨foldComplex z.1, mem_closedBall_zero_iff.mpr (fold_bounds z).1⟩, by
    apply Continuous.subtype_mk
    unfold foldComplex cap
    fun_prop⟩

theorem foldDisk_injective : Function.Injective foldDisk := by
  intro z w he
  have hr := congrArg (fun u : GenusTwo.Disk ↦ u.1.re) he
  have hi := congrArg (fun u : GenusTwo.Disk ↦ u.1.im) he
  change (foldComplex z.1).re = (foldComplex w.1).re at hr
  change (foldComplex z.1).im = (foldComplex w.1).im at hi
  rw [foldComplex_re, foldComplex_re] at hr
  rw [foldComplex_im, foldComplex_im] at hi
  have hc : cap z.1 = cap w.1 := by simp only [cap, hr]
  apply Subtype.ext
  apply Complex.ext hr
  linarith

theorem foldDisk_range : Set.range foldDisk = {z : GenusTwo.Disk | 0 ≤ z.1.im} := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    exact (fold_bounds w).2
  · intro z hz
    change 0 ≤ z.1.im at hz
    obtain ⟨hc0, hc2, _, hhi⟩ := cap_bounds z
    let w : ℂ := (z.1.re : ℂ) + (((2 * z.1.im - cap z.1 : ℝ) : ℂ) * Complex.I)
    have hwr : w.re = z.1.re := by simp [w]
    have hwi : w.im = 2 * z.1.im - cap z.1 := by simp [w]
    have hw : ‖w‖ ≤ 1 := by
      have hn := norm_sq_coordinates w
      rw [hwr, hwi] at hn
      have hy : (2 * z.1.im - cap z.1) ^ 2 ≤ (cap z.1) ^ 2 := by
        nlinarith [mul_nonneg hz (sub_nonneg.mpr hhi)]
      nlinarith [norm_nonneg w]
    refine ⟨⟨w, mem_closedBall_zero_iff.mpr hw⟩, ?_⟩
    apply Subtype.ext
    apply Complex.ext
    · exact (foldComplex_re w).trans hwr
    · change (foldComplex w).im = z.1.im
      rw [foldComplex_im, hwi]
      have hc : cap w = cap z.1 := by simp only [cap, hwr]
      rw [hc]
      ring

theorem foldDisk_inside_iff (z : GenusTwo.Disk) :
    ‖z.1‖ < 1 ↔ ‖(foldDisk z).1‖ < 1 ∧ 0 < (foldDisk z).1.im := by
  obtain ⟨hc0, hc2, hlo, hhi⟩ := cap_bounds z
  have hn := norm_sq_coordinates z.1
  have hf := norm_sq_coordinates (foldComplex z.1)
  rw [foldComplex_re, foldComplex_im] at hf
  change ‖z.1‖ < 1 ↔ ‖foldComplex z.1‖ < 1 ∧ 0 < (foldComplex z.1).im
  rw [foldComplex_im]
  constructor
  · intro hz
    have hlo' : -cap z.1 < z.1.im := by nlinarith [norm_nonneg z.1]
    have hhi' : z.1.im < cap z.1 := by nlinarith [norm_nonneg z.1]
    have ht0 : 0 < (z.1.im + cap z.1) / 2 := by linarith
    have ht1 : (z.1.im + cap z.1) / 2 < cap z.1 := by linarith
    exact ⟨by nlinarith [norm_nonneg (foldComplex z.1)], ht0⟩
  · rintro ⟨hfn, hfi⟩
    have ht : (z.1.im + cap z.1) / 2 < cap z.1 := by
      nlinarith [norm_nonneg (foldComplex z.1)]
    have hy : z.1.im ^ 2 < (cap z.1) ^ 2 := by nlinarith
    nlinarith [norm_nonneg z.1]

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
