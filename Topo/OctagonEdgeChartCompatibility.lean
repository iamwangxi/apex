import Topo.OctagonEdgeTransitionValues

/-! Analytic compatibility of the face and all actual inversion edge charts. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem interior_target_representation (w : ℂ) (hw : w ∈ interiorChart.target) :
    ∃ z : InteriorDisk, interiorChart.symm w = interiorMap z ∧ w = z.1 := by
  have hx := interiorChart.map_target hw
  rw [interiorChart_source] at hx
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, hz.symm, ?_⟩
  have he := interiorChart_apply z
  rw [hz, interiorChart.right_inv hw] at he
  exact he

theorem interior_to_edge_values {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (w : ℂ)
    (hw : w ∈ (interiorChart.symm.trans (conformalEdgeChart k ha hb hab)).source) :
    (conformalEdgeChart k ha hb hab) (interiorChart.symm w) = w ∨
      (conformalEdgeChart k ha hb hab) (interiorChart.symm w) = seamExchange k w := by
  change w ∈ interiorChart.target ∧
    interiorChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
  obtain ⟨z, hz, hwz⟩ := interior_target_representation w hw.1
  rw [conformalEdgeChart_source] at hw
  obtain ⟨p, hp⟩ := hw.2
  have hproj : projection (interiorInclusion z) = edgeBandMap k ha hb p.1.1 :=
    hz.symm.trans hp.symm
  have he := band_value_of_representative k ha hb p.1.1 (interiorInclusion z) hproj
  rw [← hp, conformalEdgeChart_apply]
  change bandComplexCoordinate k ha hb p.1.1 = w ∨
    bandComplexCoordinate k ha hb p.1.1 = seamExchange k w
  simpa only [hwz, interiorInclusion] using he

theorem interior_to_edge_mem_analyticGroupoid {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    interiorChart.symm.trans (conformalEdgeChart k ha hb hab) ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply identityInversion_groupoid _ k
  · intro w hw
    have he := interior_to_edge_values k ha hb hab w hw
    change w ∈ interiorChart.target ∧
      interiorChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
    rw [conformalEdgeChart_source] at hw
    obtain ⟨p, hp⟩ := hw.2
    have hv : (conformalEdgeChart k ha hb hab) (interiorChart.symm w) =
        bandComplexCoordinate k ha hb p.1.1 := by
      rw [← hp, conformalEdgeChart_apply]
      rfl
    intro hz
    rw [hv, hz] at he
    rcases he with he | he
    · exact bandCoordinate_ne_zero k ha hb p.1.1 he
    · exact bandCoordinate_ne_zero k ha hb p.1.1 (by simpa [seamExchange] using he)
  · intro w hw
    change w ∈ interiorChart.target ∧
      interiorChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
    obtain ⟨z, hz, hwz⟩ := interior_target_representation w hw.1
    have hinside : ‖w‖ < 1 := hwz ▸ interior_norm z
    intro he
    have hn := congrArg norm he
    rw [seamExchange_norm] at hn
    have hm : ‖w‖ * ‖w‖⁻¹ = 1 := by
      by_cases hw0 : w = 0
      · have hvalues := interior_to_edge_values k ha hb hab w hw
        rw [hw0] at hvalues
        have ht := (conformalEdgeChart k ha hb hab).map_source hw.2
        obtain ⟨p, hp⟩ := edge_target_representation k ha hb hab
          ((conformalEdgeChart k ha hb hab) (interiorChart.symm w)) ht
        rcases hvalues with hvalue | hvalue <;>
          have hzero : (conformalEdgeChart k ha hb hab) (interiorChart.symm 0) = 0 := by
            simpa [seamExchange] using hvalue
        all_goals
          have hpzero : bandComplexCoordinate k ha hb p.1.1 = 0 := by
            rw [← hp.2, hw0]; exact hzero
          exact (bandCoordinate_ne_zero k ha hb p.1.1 hpzero).elim
      · exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0)
    rw [hn] at hm
    nlinarith [norm_nonneg w]
  · exact interior_to_edge_values k ha hb hab

theorem edge_to_edge_mem_analyticGroupoid {a b c d : ℝ} (k l : Fin 8)
    (ha : 0 < a) (hb : b < 1) (hab : a < b)
    (hc : 0 < c) (hd : d < 1) (hcd : c < d) :
    (conformalEdgeChart k ha hb hab).symm.trans (conformalEdgeChart l hc hd hcd) ∈
      contDiffGroupoid ω 𝓘(ℂ) := by
  apply identityInversion_groupoid _ k
  · intro w hw
    change w ∈ (conformalEdgeChart k ha hb hab).target ∧
      (conformalEdgeChart k ha hb hab).symm w ∈ (conformalEdgeChart l hc hd hcd).source at hw
    obtain ⟨p, hp, hv⟩ := edge_target_representation k ha hb hab w hw.1
    rw [hv]
    exact bandCoordinate_ne_zero k ha hb p.1.1
  · intro w hw
    change w ∈ (conformalEdgeChart k ha hb hab).target ∧
      (conformalEdgeChart k ha hb hab).symm w ∈ (conformalEdgeChart l hc hd hcd).source at hw
    obtain ⟨p, hp, hv⟩ := edge_target_representation k ha hb hab w hw.1
    rw [hv]
    exact bandCoordinate_not_fixed k ha hb p.1.1
  · intro w hw
    change w ∈ (conformalEdgeChart k ha hb hab).target ∧
      (conformalEdgeChart k ha hb hab).symm w ∈ (conformalEdgeChart l hc hd hcd).source at hw
    obtain ⟨p, hp, hv⟩ := edge_target_representation k ha hb hab w hw.1
    rw [conformalEdgeChart_source] at hw
    obtain ⟨q, hq⟩ := hw.2
    have hproj : edgeBandMap k ha hb p.1.1 = edgeBandMap l hc hd q.1.1 :=
      hp.symm.trans hq.symm
    change conformalEdgeChart l hc hd hcd ((conformalEdgeChart k ha hb hab).symm w) = w ∨
      conformalEdgeChart l hc hd hcd ((conformalEdgeChart k ha hb hab).symm w) = seamExchange k w
    rw [← hq, conformalEdgeChart_apply, hv]
    exact bandCoordinate_overlap k l ha hb hc hd p.1.1 q.1.1 hproj

end Topo.GenusTwo.AnalyticTransitions
