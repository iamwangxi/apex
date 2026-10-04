import Topo.BranchRadialNormalizationNormalization

/-! Finite intersection sets really isolate the endpoint.  Continuity and
connectedness determine a consistent side for two polar graphs; the sign is
not an extra local-normalization axiom. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization

universe u
variable {X : Type u} [TopologicalSpace X] [T1Space X]

theorem finite_set_isolation {j : ℂ → X} (hj : Continuous j) {F : Set X}
    (hF : F.Finite) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, ‖z‖ ≤ R → j z ∈ F → j z = j 0 := by
  let V := j ⁻¹' (F \ {j 0})ᶜ
  have ho : IsOpen V := ((hF.sdiff (t := {j 0})).isClosed.isOpen_compl).preimage hj
  have h0 : (0 : ℂ) ∈ V := by simp [V]
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  refine ⟨ε / 2, by linarith, ?_⟩
  intro z hz hzF
  have hzV : z ∈ V := hb (by simpa only [Metric.mem_ball, dist_zero_right] using
    (show ‖z‖ < ε by linarith))
  by_contra hn
  exact hzV ⟨hzF, hn⟩

theorem chart_mark_free_radius {j : ℂ → MarkedSphere.Space} (hj : IsOpenEmbedding j) :
    ∃ R : ℝ, 0 < R ∧ ∀ z, ‖z‖ ≤ R → j z ∈ MarkedSphere.marks → z = 0 := by
  obtain ⟨R, hR, h⟩ := finite_set_isolation hj.continuous MarkedSphere.marks_finite
  exact ⟨R, hR, fun z hz hm ↦ hj.injective (h z hz hm)⟩

theorem finite_intersection_disk {j : ℂ → MarkedSphere.Space} (hj : IsOpenEmbedding j)
    {a b : Set MarkedSphere.Space} (hfinite : (a ∩ b).Finite) (h0 : j 0 ∈ a ∩ b) :
    ∃ R : ℝ, 0 < R ∧ (a ∩ b) ∩ carrier j R = {j 0} ∧
      (∀ z, ‖z‖ ≤ R → j z ∈ MarkedSphere.marks → z = 0) := by
  obtain ⟨R₁, hR₁, hi⟩ := finite_set_isolation hj.continuous hfinite
  obtain ⟨R₂, hR₂, hm⟩ := chart_mark_free_radius hj
  let R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  refine ⟨R, hR, ?_, fun z hz hzm ↦ hm z (hz.trans (min_le_right _ _)) hzm⟩
  ext x
  constructor
  · rintro ⟨hx, ⟨z, rfl⟩⟩
    have hz : ‖z.1‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
    exact hi z.1 (hz.trans (min_le_left _ _)) hx
  · rintro rfl
    exact ⟨h0, ⟨⟨0, by simpa only [Metric.mem_closedBall, dist_zero_right, norm_zero]
      using hR.le⟩, rfl⟩⟩

theorem polar_gap_order {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {R : ℝ}
    (hsep : ∀ r ∈ Ioc 0 R, f r ≠ g r) :
    (∀ r ∈ Ioc 0 R, 0 < f r - g r) ∨ (∀ r ∈ Ioc 0 R, 0 < g r - f r) := by
  have h := isPreconnected_Ioc.mapsTo_Ioi_or_Iio (hf.sub hg).continuousOn
    (b := (0 : ℝ)) (fun r hr ↦ sub_ne_zero.mpr (hsep r hr))
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (fun r hr ↦ by have := h hr; change f r - g r < 0 at this; linarith)

theorem disjoint_graphs_gap_order {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R : ℝ} (hinter : graph f R ∩ graph g R = {0}) :
    (∀ r ∈ Ioc 0 R, 0 < f r - g r) ∨ (∀ r ∈ Ioc 0 R, 0 < g r - f r) := by
  apply polar_gap_order hf hg
  intro r hr he
  have hm : polar r (f r) ∈ graph f R ∩ graph g R :=
    ⟨⟨r, ⟨hr.1.le, hr.2⟩, rfl⟩, ⟨r, ⟨hr.1.le, hr.2⟩, congrArg (polar r) he⟩⟩
  rw [hinter] at hm
  have hn := congrArg norm (show polar r (f r) = 0 from hm)
  simp only [norm_polar, abs_of_pos hr.1, norm_zero] at hn
  linarith [hr.1]

end Topo.BranchRadialNormalization
