import Topo.BranchedArcLiftNoRetraction
import Mathlib.Analysis.Convex.GaugeRescale

/-! Punctured closed disks retract onto their boundary. The center-moving
homeomorphism is constructed by Mathlib's gauge rescale theorem. -/
noncomputable section
open Set Topology Metric

namespace Topo.GenusTwoPreimages

/-- Move any interior point to zero while preserving the boundary set. -/
theorem disk_point_moving_homeomorph (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ h : ℂ ≃ₜ ℂ, h q = 0 ∧ h '' closedBall 0 1 = closedBall 0 1 ∧
      h '' sphere 0 1 = sphere 0 1 := by
  have hS : closedBall (-q) 1 ∈ 𝓝 (0 : ℂ) := by
    apply Filter.mem_of_superset (isOpen_ball.mem_nhds (show (0 : ℂ) ∈ ball (-q) 1 by
      simpa [Metric.mem_ball, dist_eq_norm] using hq))
    exact ball_subset_closedBall
  have hT : closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := closedBall_mem_nhds 0 one_pos
  let g := gaugeRescaleHomeomorph (closedBall (-q) 1) (closedBall (0 : ℂ) 1)
    (convex_closedBall _ _) hS (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
    (convex_closedBall _ _) hT (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
  have hg : g '' closedBall (-q) 1 = closedBall 0 1 := by
    simpa only [Metric.isClosed_closedBall.closure_eq] using
      image_gaugeRescaleHomeomorph_closure (convex_closedBall (-q) 1) hS
        (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
        (convex_closedBall (0 : ℂ) 1) hT
        (NormedSpace.isVonNBounded_of_isBounded ℝ isBounded_closedBall)
  let t : ℂ ≃ₜ ℂ := Homeomorph.addRight (-q)
  have ht : t '' closedBall 0 1 = closedBall (-q) 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [t, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_assoc] using hx
    · intro hz
      refine ⟨z + q, ?_, ?_⟩
      · simpa [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg] using hz
      · change z + q + -q = z
        abel
  let h : ℂ ≃ₜ ℂ := t.trans g
  have hq0 : h q = 0 := by
    change gaugeRescale (closedBall (-q) 1) (closedBall (0 : ℂ) 1) (q + -q) = 0
    simp
  have hi : h '' closedBall 0 1 = closedBall 0 1 := by
    calc h '' closedBall 0 1 = g '' (t '' closedBall 0 1) := (Set.image_image g t _).symm
         _ = closedBall 0 1 := by rw [ht, hg]
  refine ⟨h, hq0, hi, ?_⟩
  have hf := h.image_frontier (closedBall (0 : ℂ) 1)
  rwa [hi, frontier_closedBall 0 (by norm_num)] at hf

/-- Radial normalization in the complex plane. -/
def unitDirection (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, by
    change (‖z‖⁻¹ : ℝ) • z ∈ sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

/-- A puncture at any interior point, with the boundary fixed literally. -/
theorem punctured_disk_retraction (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ r : C({z : ℂ // z ≠ q}, Circle),
      ∀ z : Circle, r ⟨z, by
        intro h
        have hn := congrArg norm h
        exact hq.ne (hn.symm.trans (Circle.norm_coe z))⟩ = z := by
  obtain ⟨h, hq0, _, hSphere⟩ := disk_point_moving_homeomorph q hq
  let b : Circle ≃ₜ Circle :=
    (h.image (sphere (0 : ℂ) 1)).trans (Homeomorph.setCongr hSphere)
  have hn : ∀ z : {z : ℂ // z ≠ q}, h z ≠ 0 := by
    intro z he
    exact z.2 (h.injective (he.trans hq0.symm))
  let r : C({z : ℂ // z ≠ q}, Circle) :=
    ⟨fun z ↦ b.symm (unitDirection (h z) (hn z)), by
      apply b.symm.continuous.comp
      apply Continuous.subtype_mk
      dsimp [unitDirection]
      exact (((h.continuous.comp continuous_subtype_val).norm.inv₀
        (fun z ↦ norm_ne_zero_iff.mpr (hn z))).smul
          (h.continuous.comp continuous_subtype_val))⟩
  refine ⟨r, ?_⟩
  intro z
  have hz : ‖h (z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp
    (hSphere.le ⟨z, z.2, rfl⟩)
  apply b.injective
  change b (b.symm (unitDirection _ _)) = b z
  rw [Homeomorph.apply_symm_apply]
  apply Circle.coe_injective
  change (‖h (z : ℂ)‖⁻¹ : ℝ) • h (z : ℂ) = h (z : ℂ)
  rw [hz, inv_one, one_smul]

end Topo.GenusTwoPreimages
