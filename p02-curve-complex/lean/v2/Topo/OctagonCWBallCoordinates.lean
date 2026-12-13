import Topo.OctagonCellDecomposition
import Mathlib.Topology.Algebra.Module.Equiv

/-! Norm-preserving ball transport for the optional Mathlib CW domain adapter. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.CWCertification
universe u v
variable {E : Type u} {F : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

def radialTransport (e : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖e x‖) • e x

theorem radialTransport_zero (e : E ≃L[ℝ] F) : radialTransport e 0 = 0 := by
  simp [radialTransport]

theorem radialTransport_norm (e : E ≃L[ℝ] F) (x : E) : ‖radialTransport e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x; simp [radialTransport_zero]
  have he : e x ≠ 0 := by intro h; exact hx (e.injective (h.trans e.map_zero.symm))
  have hp : 0 < ‖x‖ / ‖e x‖ := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr he)
  rw [radialTransport, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)

theorem radialTransport_inverse (e : E ≃L[ℝ] F) (x : E) :
    radialTransport e.symm (radialTransport e x) = x := by
  by_cases hx : x = 0
  · subst x; simp [radialTransport_zero]
  have he : e x ≠ 0 := by intro h; exact hx (e.injective (h.trans e.map_zero.symm))
  let r : ℝ := ‖x‖ / ‖e x‖
  have hr : 0 < r := div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr he)
  have hi : e.symm (radialTransport e x) = r • x := by
    simp [radialTransport, r]
  change (‖radialTransport e x‖ / ‖e.symm (radialTransport e x)‖) •
    e.symm (radialTransport e x) = x
  rw [radialTransport_norm, hi, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
  have hscalar : (‖x‖ / (r * ‖x‖)) * r = 1 := by
    field_simp [ne_of_gt hr, norm_ne_zero_iff.mpr hx]
  rw [hscalar, one_smul]

theorem radialTransport_continuous (e : E ≃L[ℝ] F) : Continuous (radialTransport e) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, radialTransport_zero]
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    simpa only [ContinuousAt, radialTransport_norm, norm_zero] using
      continuous_norm.continuousAt (x := (0 : E))
  · have he : e x ≠ 0 := by intro h; exact hx (e.injective (h.trans e.map_zero.symm))
    exact (continuous_norm.continuousAt.div e.continuous.continuousAt.norm
      (norm_ne_zero_iff.mpr he)).smul e.continuous.continuousAt

def normMatchingHomeomorph (e : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := radialTransport e
  invFun := radialTransport e.symm
  left_inv := radialTransport_inverse e
  right_inv := by intro x; simpa using radialTransport_inverse e.symm x
  continuous_toFun := radialTransport_continuous e
  continuous_invFun := radialTransport_continuous e.symm

def openBallHomeomorph (e : E ≃L[ℝ] F) :
    Metric.ball (0 : E) 1 ≃ₜ Metric.ball (0 : F) 1 :=
  (normMatchingHomeomorph e).subtype (by
    intro x
    simp only [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < 1 ↔ ‖radialTransport e x‖ < 1
    rw [radialTransport_norm])

def closedBallHomeomorph (e : E ≃L[ℝ] F) :
    Metric.closedBall (0 : E) 1 ≃ₜ Metric.closedBall (0 : F) 1 :=
  (normMatchingHomeomorph e).subtype (by
    intro x
    simp only [Metric.mem_closedBall, dist_zero_right]
    change ‖x‖ ≤ 1 ↔ ‖radialTransport e x‖ ≤ 1
    rw [radialTransport_norm])

def planeLinearEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

def planeOpenBall : Metric.ball (0 : Fin 2 → ℝ) 1 ≃ₜ InteriorDisk :=
  openBallHomeomorph planeLinearEquiv

def planeClosedBall : Metric.closedBall (0 : Fin 2 → ℝ) 1 ≃ₜ Disk :=
  closedBallHomeomorph planeLinearEquiv

end Topo.GenusTwo.CWCertification
