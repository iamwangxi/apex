import Topo.PLBigonSurgeryFinitePL
import Mathlib.Topology.Algebra.ConstMulAction

/-! Alexander isotopy of the closed disc by identity extension and scaling conjugacy. -/

noncomputable section
open Set Topology Filter
attribute [local instance] Classical.propDecidable

namespace Topo.DiskAlexanderScaling
open MarkedSphere ClassicalInputs

/-- Identity extension of a boundary-fixed disc homeomorphism to the plane. -/
def planeExtension (h : ClosedDisc ≃ₜ ClosedDisc)
    (hf : ∀ z ∈ discBoundary, h z = z) : Plane ≃ₜ Plane :=
  AmbientIsotopy.extensionHomeomorph Metric.isClosed_closedBall h (by
    intro z hz
    apply hf z
    change ‖z.1‖ = 1
    rw [frontier_closedBall (0 : Plane) (by norm_num : (1 : ℝ) ≠ 0)] at hz
    simpa using hz)

theorem planeExtension_inside (h : ClosedDisc ≃ₜ ClosedDisc)
    (hf : ∀ z ∈ discBoundary, h z = z) (z : ClosedDisc) :
    planeExtension h hf z.1 = (h z).1 :=
  AmbientIsotopy.extensionValue_inside h z

theorem planeExtension_fixed (h : ClosedDisc ≃ₜ ClosedDisc)
    (hf : ∀ z ∈ discBoundary, h z = z) (x : Plane) (hx : 1 ≤ ‖x‖) :
    planeExtension h hf x = x := by
  by_cases hd : x ∈ Metric.closedBall (0 : Plane) 1
  · have hn : ‖x‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hd) hx
    exact (planeExtension_inside h hf ⟨x, hd⟩).trans
      (congrArg Subtype.val (hf ⟨x, hd⟩ hn))
  · exact AmbientIsotopy.extensionValue_outside h hd

/-- Fixing the exterior of the unit ball forces preservation of the ball. -/
theorem norm_image_le (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) {x : Plane} (hx : ‖x‖ ≤ 1) :
    ‖e x‖ ≤ 1 := by
  by_contra hn
  have hy : e (e x) = e x := he (e x) (le_of_lt (lt_of_not_ge hn))
  have hxy : e x = x := e.injective hy
  rw [hxy] at hn
  exact hn hx

theorem mem_ball_iff (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (x : Plane) :
    x ∈ Metric.closedBall (0 : Plane) 1 ↔ e x ∈ Metric.closedBall (0 : Plane) 1 := by
  simp only [mem_closedBall_zero_iff]
  constructor
  · exact norm_image_le e he
  · intro hx
    by_contra hn
    rw [he x (le_of_lt (lt_of_not_ge hn))] at hx
    exact hn hx

/-- Positive-time scaling conjugacy, with the identity at time zero. -/
def scaledHomeomorph (e : Plane ≃ₜ Plane) (t : unitInterval) : Plane ≃ₜ Plane :=
  if ht : (t : ℝ) = 0 then Homeomorph.refl Plane
  else ((Homeomorph.smulOfNeZero (t : ℝ) ht).symm.trans e).trans
    (Homeomorph.smulOfNeZero (t : ℝ) ht)

theorem scaled_apply (e : Plane ≃ₜ Plane) (t : unitInterval) (x : Plane)
    (ht : (t : ℝ) ≠ 0) :
    scaledHomeomorph e t x = (t : ℝ) • e ((t : ℝ)⁻¹ • x) := by
  simp [scaledHomeomorph, ht]

theorem scaled_zero (e : Plane ≃ₜ Plane) (x : Plane) :
    scaledHomeomorph e 0 x = x := by simp [scaledHomeomorph]

theorem scaled_fixed (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (t : unitInterval) (x : Plane)
    (hx : (t : ℝ) ≤ ‖x‖) : scaledHomeomorph e t x = x := by
  by_cases ht : (t : ℝ) = 0
  · simp [scaledHomeomorph, ht]
  · have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hn : 1 ≤ ‖(t : ℝ)⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact (le_inv_mul_iff₀ hp).mpr (by simpa using hx)
    rw [scaled_apply e t x ht, he _ hn, smul_smul, mul_inv_cancel₀ ht, one_smul]

theorem scaled_norm_le (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (t : unitInterval) (x : Plane)
    (hx : ‖x‖ ≤ (t : ℝ)) : ‖scaledHomeomorph e t x‖ ≤ (t : ℝ) := by
  by_cases ht : (t : ℝ) = 0
  · simpa [scaledHomeomorph, ht] using hx
  · have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hn : ‖(t : ℝ)⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
      exact (inv_mul_le_iff₀ hp).mpr (by simpa using hx)
    rw [scaled_apply e t x ht, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    simpa using mul_le_mul_of_nonneg_left (norm_image_le e he hn) t.2.1

/-- Uniform displacement estimate, valid with both space and time varying. -/
theorem scaled_displacement (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (t : unitInterval) (x : Plane) :
    dist x (scaledHomeomorph e t x) ≤ 2 * (t : ℝ) := by
  by_cases hx : (t : ℝ) ≤ ‖x‖
  · rw [scaled_fixed e he t x hx, dist_self]
    exact mul_nonneg (by norm_num) t.2.1
  · rw [dist_eq_norm]
    have hnorm := scaled_norm_le e he t x (le_of_lt (lt_of_not_ge hx))
    calc
      ‖x - scaledHomeomorph e t x‖ ≤ ‖x‖ + ‖scaledHomeomorph e t x‖ := norm_sub_le _ _
      _ ≤ 2 * (t : ℝ) := by linarith [lt_of_not_ge hx]

theorem continuous_scaled (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) :
    Continuous (fun p : Plane × unitInterval ↦ scaledHomeomorph e p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hc : Continuous (fun q : Plane × unitInterval ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  by_cases ht : (p.2 : ℝ) = 0
  · have hdist : Tendsto
        (fun q : Plane × unitInterval ↦ dist q.1 (scaledHomeomorph e q.2 q.1))
        (𝓝 p) (𝓝 0) := by
      have htime : Tendsto (fun q : Plane × unitInterval ↦ 2 * (q.2 : ℝ))
          (𝓝 p) (𝓝 (2 * (p.2 : ℝ))) := (hc.const_mul 2).continuousAt
      have htime0 : Tendsto (fun q : Plane × unitInterval ↦ 2 * (q.2 : ℝ))
          (𝓝 p) (𝓝 0) := by simpa only [ht, mul_zero] using htime
      exact squeeze_zero
        (f := fun q : Plane × unitInterval ↦ dist q.1 (scaledHomeomorph e q.2 q.1))
        (g := fun q : Plane × unitInterval ↦ 2 * (q.2 : ℝ))
        (fun q ↦ dist_nonneg) (fun q ↦ scaled_displacement e he q.2 q.1) htime0
    have hfst : Tendsto (fun q : Plane × unitInterval ↦ q.1) (𝓝 p) (𝓝 p.1) :=
      continuous_fst.continuousAt
    have hlim : Tendsto (fun q : Plane × unitInterval ↦ scaledHomeomorph e q.2 q.1)
        (𝓝 p) (𝓝 p.1) := hfst.congr_dist hdist
    change Tendsto (fun q : Plane × unitInterval ↦ scaledHomeomorph e q.2 q.1)
      (𝓝 p) (𝓝 (scaledHomeomorph e p.2 p.1))
    have hzero : scaledHomeomorph e p.2 p.1 = p.1 := by
      simp [scaledHomeomorph, ht]
    rw [hzero]
    exact hlim
  · have hform : ContinuousAt
        (fun q : Plane × unitInterval ↦ (q.2 : ℝ) • e ((q.2 : ℝ)⁻¹ • q.1)) p :=
      hc.continuousAt.smul (e.continuous.continuousAt.comp
        (hc.continuousAt.inv₀ ht |>.smul continuous_fst.continuousAt))
    apply hform.congr_of_eventuallyEq
    filter_upwards [hc.continuousAt.eventually_ne ht] with q hq
    exact scaled_apply e q.2 q.1 hq

/-- Restrict the scaling conjugacy to the preserved closed unit ball. -/
def discSlice (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (t : unitInterval) : ClosedDisc ≃ₜ ClosedDisc :=
  (scaledHomeomorph e t).subtype (mem_ball_iff (scaledHomeomorph e t)
    (fun x hx ↦ scaled_fixed e he t x (t.2.2.trans hx)))

theorem discSlice_apply (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) (t : unitInterval) (z : ClosedDisc) :
    (discSlice e he t z).1 = scaledHomeomorph e t z.1 := rfl

def discIsotopy (e : Plane ≃ₜ Plane)
    (he : ∀ x, 1 ≤ ‖x‖ → e x = x) : AmbientIsotopy discBoundary where
  slice := discSlice e he
  continuous := by
    apply Continuous.subtype_mk
    exact (continuous_scaled e he).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  at_zero z := Subtype.ext (scaled_zero e z.1)
  fixed t z hz := by
    apply Subtype.ext
    exact scaled_fixed e he t z.1 (by
      change ‖z.1‖ = 1 at hz
      rw [hz]
      exact t.2.2)

/-- Alexander's trick for every boundary-fixed self-homeomorphism of the closed disc. -/
theorem diskAlexander : Topo.PLBigonSurgery.DiskAlexander := by
  intro h hf
  refine ⟨discIsotopy (planeExtension h hf) (planeExtension_fixed h hf), ?_⟩
  apply Homeomorph.ext
  intro z
  apply Subtype.ext
  change scaledHomeomorph (planeExtension h hf) 1 z.1 = (h z).1
  rw [scaled_apply _ _ _ (by norm_num)]
  simpa using planeExtension_inside h hf z

end Topo.DiskAlexanderScaling
