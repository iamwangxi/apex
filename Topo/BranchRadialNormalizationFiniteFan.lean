import Topo.BranchRadialNormalizationPolar
import Mathlib.Topology.Separation.Connected

/-! The finite-fan part of the proposed PL shortcut: a continuous embedded
interval leaving the origin and having finitely many directions has precisely
one radial germ. This is a proved connectedness/IVT result, not a tame-arc input. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute

def direction (z : ℂ) : ℂ := ‖z‖⁻¹ • z

theorem norm_direction {z : ℂ} (hz : z ≠ 0) : ‖direction z‖ = 1 := by
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

theorem norm_smul_direction (z : ℂ) : ‖z‖ • direction z = z := by
  by_cases hz : z = 0
  · simp [hz, direction]
  · rw [direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

theorem finite_directions_constant (γ : unitInterval → ℂ) (hc : Continuous γ)
    (hinj : Function.Injective γ) (h0 : γ 0 = 0) (F : Set ℂ) (hF : F.Finite)
    (hdir : ∀ t, t ≠ 0 → direction (γ t) ∈ F) :
    ∀ t, t ≠ 0 → direction (γ t) = direction (γ 1) := by
  let P := {t : unitInterval | 0 < t}
  let D : P → ℂ := fun t ↦ direction (γ t.1)
  have hn : ∀ t : P, γ t.1 ≠ 0 := by
    intro t he
    have ht : t.1 = 0 := hinj (he.trans h0.symm)
    exact (ne_of_gt t.2) ht
  have hD : Continuous D := by
    have hg : Continuous (fun t : P ↦ γ t.1) := hc.comp continuous_subtype_val
    exact (hg.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (hn t))).smul hg
  letI : PreconnectedSpace P := Subtype.preconnectedSpace isPreconnected_Ioi
  have hp : IsPreconnected (Set.range D) := isPreconnected_range hD
  have hf : (Set.range D).Finite := hF.subset (by
    rintro z ⟨t, rfl⟩
    exact hdir t.1 (ne_of_gt t.2))
  intro t ht
  have htp : 0 < t := by
    have ht0 : 0 ≤ t := bot_le
    exact lt_of_le_of_ne ht0 (Ne.symm ht)
  let s : P := ⟨t, htp⟩
  let e : P := ⟨1, by change (0 : ℝ) < 1; norm_num⟩
  by_contra hne
  exact hf.not_infinite (hp.infinite_of_nontrivial
    ⟨D s, ⟨s, rfl⟩, D e, ⟨e, rfl⟩, hne⟩)

/-- The radius need not already be a strictly monotone parameter. IVT fills
every radius up to the endpoint norm; the finite fan supplies the unique ray. -/
theorem finite_fan_radial_germ (γ : unitInterval → ℂ) (hc : Continuous γ)
    (hinj : Function.Injective γ) (h0 : γ 0 = 0) (F : Set ℂ) (hF : F.Finite)
    (hdir : ∀ t, t ≠ 0 → direction (γ t) ∈ F) :
    ∃ R : ℝ, 0 < R ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      Set.range γ ∩ Metric.closedBall 0 R = {z | ∃ r ∈ Icc 0 R, z = r • u} := by
  have h1 : γ 1 ≠ 0 := by
    intro he
    have ht := hinj (he.trans h0.symm)
    norm_num at ht
  let R := ‖γ 1‖
  let u := direction (γ 1)
  have hR : 0 < R := norm_pos_iff.mpr h1
  have hray : ∀ t, γ t = ‖γ t‖ • u := by
    intro t
    by_cases ht : t = 0
    · subst t; simp [h0]
    · change γ t = ‖γ t‖ • direction (γ 1)
      rw [← finite_directions_constant γ hc hinj h0 F hF hdir t ht]
      exact (norm_smul_direction _).symm
  have hn : IsPreconnected (Set.range (fun t ↦ ‖γ t‖)) :=
    isPreconnected_range hc.norm
  have hfill : ∀ r ∈ Icc 0 R, ∃ t, ‖γ t‖ = r := by
    intro r hr
    apply hn.ordConnected.out (show 0 ∈ Set.range (fun t ↦ ‖γ t‖) from
      ⟨0, by change ‖γ 0‖ = 0; rw [h0, norm_zero]⟩)
      (show R ∈ Set.range (fun t ↦ ‖γ t‖) from ⟨1, rfl⟩) hr
  refine ⟨R, hR, u, norm_direction h1, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, ht⟩
    exact ⟨‖γ t‖, ⟨norm_nonneg _, by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ht⟩, hray t⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨t, ht⟩ := hfill r hr
    refine ⟨⟨t, ?_⟩, ?_⟩
    · rw [hray t, ht]
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_smul,
        u, norm_direction h1, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1]
      exact hr.2

end Topo.BranchRadialNormalizationPLRoute
