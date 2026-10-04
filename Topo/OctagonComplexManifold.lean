import Topo.OctagonEdgeChartCompatibility

/-! Unconditional analytic-manifold certification of the fixed octagon model. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem analytic_transition_symm {e f : OpenPartialHomeomorph Space ℂ}
    (h : e.symm.trans f ∈ contDiffGroupoid ω 𝓘(ℂ)) :
    f.symm.trans e ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  have hs := (contDiffGroupoid ω 𝓘(ℂ)).symm h
  simpa only [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] using hs

/-- Every ordered chart overlap, including both inverse directions, is analytic. -/
theorem conformalAtlas_compatible (e f : OpenPartialHomeomorph Space ℂ)
    (he : e ∈ conformalAtlas) (hf : f ∈ conformalAtlas) :
    e.symm.trans f ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rcases he with rfl | rfl | ⟨k, a, b, ha, hb, hab, rfl⟩
  · rcases hf with rfl | rfl | ⟨l, c, d, hc, hd, hcd, rfl⟩
    · exact symm_trans_mem_contDiffGroupoid _
    · exact analytic_transition_symm root_to_interior_mem_analyticGroupoid
    · exact interior_to_edge_mem_analyticGroupoid l hc hd hcd
  · rcases hf with rfl | rfl | ⟨l, c, d, hc, hd, hcd, rfl⟩
    · exact root_to_interior_mem_analyticGroupoid
    · exact symm_trans_mem_contDiffGroupoid _
    · exact root_to_edge_mem_analyticGroupoid l hc hd hcd
  · rcases hf with rfl | rfl | ⟨l, c, d, hc, hd, hcd, rfl⟩
    · exact analytic_transition_symm (interior_to_edge_mem_analyticGroupoid k ha hb hab)
    · exact analytic_transition_symm (root_to_edge_mem_analyticGroupoid k ha hb hab)
    · exact edge_to_edge_mem_analyticGroupoid k l ha hb hab hc hd hcd

theorem conformalAtlas_transition_contDiffOn (e f : OpenPartialHomeomorph Space ℂ)
    (he : e ∈ conformalAtlas) (hf : f ∈ conformalAtlas) :
    ContDiffOn ℂ ω (e.symm.trans f) (e.symm.trans f).source := by
  have h := conformalAtlas_compatible e f he hf
  simpa [contDiffPregroupoid, Function.comp_def] using h.1

/-- Complex differentiability on the actual open overlap, without any new premise. -/
theorem conformalAtlas_transition_differentiableOn (e f : OpenPartialHomeomorph Space ℂ)
    (he : e ∈ conformalAtlas) (hf : f ∈ conformalAtlas) :
    DifferentiableOn ℂ (e.symm.trans f) (e.symm.trans f).source :=
  (conformalAtlas_transition_contDiffOn e f he hf).differentiableOn (by simp)

/-- The standard Mathlib analytic-manifold interface for the constructed atlas. -/
theorem spaceAnalyticManifold :
    letI := conformalChartedSpace
    IsManifold 𝓘(ℂ) ω Space := by
  letI := conformalChartedSpace
  letI : HasGroupoid Space (contDiffGroupoid ω 𝓘(ℂ)) := {
    compatible := by
      intro e f he hf
      exact conformalAtlas_compatible e f he hf }
  exact IsManifold.mk' 𝓘(ℂ) ω Space

instance conformalIsManifold :
    letI := conformalChartedSpace
    IsManifold 𝓘(ℂ) ω Space := spaceAnalyticManifold

/-- The fixed space has an analytic complex atlas unconditionally. -/
theorem analyticAtlasExists : HolomorphicCoordinates.AnalyticAtlasExists :=
  ⟨conformalChartedSpace, spaceAnalyticManifold⟩

end Topo.GenusTwo.AnalyticTransitions
