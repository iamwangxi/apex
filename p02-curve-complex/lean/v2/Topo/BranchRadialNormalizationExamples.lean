import Topo.BranchRadialNormalizationBranchNormalization
import Mathlib.Analysis.Real.Pi.Bounds

/-! Nonvacuous checks in the branched-square model.  In particular the two
initial arcs have the SAME departure direction; they are not already the
opposite-ray normal form. No cover of the polygon is claimed by this example. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationExamples
open BranchRadialNormalization

def bent (t : unitInterval) : ℂ := polar t ((t : ℝ) / 4)
def straight (t : unitInterval) : ℂ := polar t 0

theorem bent_continuous : Continuous bent := by unfold bent polar phase; fun_prop
theorem straight_continuous : Continuous straight := by unfold straight polar phase; fun_prop
theorem bent_embedding : IsClosedEmbedding bent := by
  apply bent_continuous.isClosedEmbedding
  intro s t he
  have hn := congrArg norm he
  simp only [bent, norm_polar, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1] at hn
  exact Subtype.ext hn
theorem straight_embedding : IsClosedEmbedding straight := by
  apply straight_continuous.isClosedEmbedding
  intro s t he
  have hn := congrArg norm he
  simp only [straight, norm_polar, abs_of_nonneg s.2.1, abs_of_nonneg t.2.1] at hn
  exact Subtype.ext hn

theorem bent_range : Set.range bent = graph (fun r ↦ r / 4) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩
theorem straight_range : Set.range straight = graph (fun _ ↦ 0) 1 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem gap (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < r / 4 - 0 ∧ r / 4 - 0 < 2 * Real.pi := by
  constructor
  · linarith
  · have hp := Real.pi_gt_three; linarith

theorem initial_arcs_meet_only_at_center : Set.range bent ∩ Set.range straight = {0} := by
  rw [bent_range, straight_range]
  exact graph_inter_eq_center (by norm_num) gap

/-- The initial polar directions agree at r=0, even though the two embedded
arcs have disjoint punctured germs. -/
theorem same_initial_direction : phase ((0 : ℝ) / 4) = phase 0 := by norm_num

def bendAngle (r : ℝ) : ℝ := cutoff 1 r * (Real.pi - r / 4)
theorem bendAngle_continuous : Continuous bendAngle := by
  unfold bendAngle
  exact (continuous_cutoff 1).mul (continuous_const.sub (continuous_id.div_const 4))
def bendMotion : AmbientIsotopy ({0} : Set ℂ) := twistIsotopy bendAngle bendAngle_continuous

theorem bendMotion_inner (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 3) :
    bendMotion.slice 1 (polar r (r / 4)) = -(r : ℂ) := by
  change twist bendAngle 1 (polar r (r / 4)) = _
  rw [twist_polar hr0 (fun r ↦ r / 4) bendAngle 1]
  have he : r / 4 + 1 * bendAngle r = Real.pi := by
    exact normalize_inner (by norm_num) hr1 (fun r ↦ r / 4) Real.pi
  rw [he]
  simp [polar]

theorem bendMotion_outer (t : unitInterval) (z : ℂ) (hz : 2 / 3 ≤ ‖z‖) :
    bendMotion.slice t z = z := by
  change twist bendAngle t z = z
  have hz' : 2 * (1 : ℝ) / 3 ≤ ‖z‖ := by simpa only [mul_one] using hz
  simp [twist, bendAngle, cutoff_outer (by norm_num : (0 : ℝ) < 1) hz']

theorem bendMotion_preserves_intersections (t : unitInterval) :
    bendMotion.slice t '' Set.range bent ∩ Set.range straight = {0} := by
  rw [bent_range, straight_range]
  change twist bendAngle t '' graph (fun r ↦ r / 4) 1 ∩ graph (fun _ ↦ 0) 1 = {0}
  rw [twist_image_graph]
  apply graph_inter_eq_center (by norm_num)
  intro r hr0 hr1
  have h := normalize_gap (R := 1) (f := fun r ↦ r / 4) (g := fun _ ↦ 0) t (gap r hr0 hr1)
  simpa [normalizeAngle, bendAngle] using h

theorem bendMotion_nontrivial :
    bendMotion.slice 1 (polar (1 / 6) ((1 / 6) / 4)) ≠
      polar (1 / 6) ((1 / 6) / 4) := by
  rw [bendMotion_inner (1 / 6) (by norm_num) (by norm_num)]
  intro he
  have hp : -((1 / 6 : ℝ) : ℂ) = polar (1 / 6) Real.pi := by simp [polar]
  have hphase : phase Real.pi = phase ((1 / 6 : ℝ) / 4) := by
    apply mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (by norm_num : (1 / 6 : ℝ) ≠ 0))
    exact hp.symm.trans he
  exact phase_ne_of_gap (a := Real.pi) (b := (1 / 6) / 4)
    (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_pos]) hphase

/-- The actual square-model preimages of the resulting opposite ray germs
are the imaginary and real axes and meet in exactly ONE point. -/
theorem normalized_square_sanity :
    (fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ Real.pi) (1 / 3) ∩
      (fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ 0) (1 / 3) = {0} ∧
    ((fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ Real.pi) (1 / 3) ∩
      (fun z : ℂ ↦ z ^ 2) ⁻¹' graph (fun _ ↦ 0) (1 / 3)).ncard = 1 := by
  have he := square_ray_intersection (by norm_num : (0 : ℝ) ≤ 1 / 3)
  exact ⟨he, by rw [he]; exact Set.ncard_singleton 0⟩

end Topo.BranchRadialNormalizationExamples
