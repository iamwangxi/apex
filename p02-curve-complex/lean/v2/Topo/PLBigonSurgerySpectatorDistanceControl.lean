import Topo.PLBigonSurgerySpectatorProfileCollar
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2

theorem dist_direction {w : ℂ} (hw : w ≠ 0) (hn : ‖w‖ ≤ 1) :
    dist (w / (‖w‖ : ℂ)) w = 1 - ‖w‖ := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [dist_eq_norm]
  have he : w / (‖w‖ : ℂ) - w = ((1 / ‖w‖ - 1 : ℝ) : ℂ) * w := by
    push_cast
    field_simp
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have ha : |1 / ‖w‖ - 1| * ‖w‖ = |1 - ‖w‖| := by
    rw [← abs_of_pos hwn, ← abs_mul, abs_of_pos hwn]
    congr 1
    field_simp
  rw [ha, abs_of_nonneg (sub_nonneg.mpr hn)]

theorem annulus_avoids {B : Set ℂ} {w : ℂ} {ρ : ℝ}
    (hw : w ≠ 0) (hn : ‖w‖ < 1) (hthin : 1 - ρ ≤ ‖w‖)
    (hρ : ρ ≤ Metric.infDist (w / (‖w‖ : ℂ)) B / 2) : w ∉ B := by
  intro hwB
  have hdist := Metric.infDist_le_dist_of_mem (x := w / (‖w‖ : ℂ)) hwB
  rw [dist_direction hw hn.le] at hdist
  linarith

theorem boundary_smul_avoids {B : Set ℂ} {u : ℂ} {ρ : ℝ}
    (hu : ‖u‖ = 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hthin : ρ ≤ Metric.infDist u B / 2) : (1 - ρ) • u ∉ B := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; norm_num at hu
  have hl : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hw : (1 - ρ) • u ≠ 0 := smul_ne_zero hl.ne' hu0
  have hn : ‖(1 - ρ) • u‖ = 1 - ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, hu, mul_one]
  apply annulus_avoids hw (by rw [hn]; linarith) (by rw [hn])
  rw [dir_smul hl hu0, hu, Complex.ofReal_one, div_one]
  exact hthin

end Topo.PLBigonSurgery.G2
