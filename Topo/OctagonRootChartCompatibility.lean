import Topo.OctagonTransitionCoordinateValues

/-! Analytic compatibility of the fourth-root chart with the face and all edge charts. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem interiorChart_ne_vertex {x : Space} (hx : x ∈ interiorChart.source) :
    x ≠ singularVertex := by
  rw [interiorChart_source] at hx
  obtain ⟨z, rfl⟩ := hx
  intro h
  have hn := projection_norm_eq h
  have hv : ‖(vertex 0).1‖ = 1 := edge_on_boundary 0 0
  have he : ‖z.1‖ = 1 := hn.trans hv
  exact (ne_of_lt (interior_norm z)) he

theorem conformalEdgeChart_ne_vertex {a b : ℝ} (k : Fin 8) (ha : 0 < a)
    (hb : b < 1) (hab : a < b) {x : Space}
    (hx : x ∈ (conformalEdgeChart k ha hb hab).source) : x ≠ singularVertex := by
  rw [conformalEdgeChart_source] at hx
  obtain ⟨p, rfl⟩ := hx
  exact bandMap_ne_vertex k ha hb p.1.1

theorem root_to_interior_mem_analyticGroupoid :
    rootVertexChart.symm.trans interiorChart ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply rootBranch_groupoid
  · intro w hw
    change w ∈ rootVertexChart.target ∧ rootVertexChart.symm w ∈ interiorChart.source at hw
    obtain ⟨i, p, hx, hv, hn⟩ := root_target_representation w hw.1
    exact hn
  · intro w hw
    change w ∈ rootVertexChart.target ∧ rootVertexChart.symm w ∈ interiorChart.source at hw
    intro hz
    rw [hz, rootVertexChart_symm_zero] at hw
    exact interiorChart_ne_vertex hw.2 rfl
  · intro w hw
    change w ∈ rootVertexChart.target ∧ rootVertexChart.symm w ∈ interiorChart.source at hw
    obtain ⟨i, p, hx, hroot, hn⟩ := root_target_representation w hw.1
    rw [interiorChart_source] at hw
    obtain ⟨z, hz⟩ := hw.2
    obtain ⟨a, b, hbranch⟩ := cornerInverse_is_rootBranch i
    have hy : (cornerDiskMap (cornerOrder i) p).1 = rootBranch a b w := by
      rw [← cornerInverse_root, ← hroot, hbranch]
    have he : interiorInclusion z = cornerDiskMap (cornerOrder i) p :=
      (interior_fiber (interior_norm z)).mp (hz.trans hx)
    refine ⟨a, b, ?_⟩
    change interiorChart (rootVertexChart.symm w) = rootBranch a b w
    rw [← hz, interiorChart_apply]
    exact (congrArg Subtype.val he).trans hy

theorem root_to_edge_mem_analyticGroupoid {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    rootVertexChart.symm.trans (conformalEdgeChart k ha hb hab) ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  apply rootBranch_groupoid
  · intro w hw
    change w ∈ rootVertexChart.target ∧
      rootVertexChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
    obtain ⟨i, p, hx, hv, hn⟩ := root_target_representation w hw.1
    exact hn
  · intro w hw
    change w ∈ rootVertexChart.target ∧
      rootVertexChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
    intro hz
    rw [hz, rootVertexChart_symm_zero] at hw
    exact conformalEdgeChart_ne_vertex k ha hb hab hw.2 rfl
  · intro w hw
    change w ∈ rootVertexChart.target ∧
      rootVertexChart.symm w ∈ (conformalEdgeChart k ha hb hab).source at hw
    obtain ⟨i, p, hx, hroot, hn⟩ := root_target_representation w hw.1
    rw [conformalEdgeChart_source] at hw
    obtain ⟨q, hq⟩ := hw.2
    obtain ⟨a, b, hbranch⟩ := cornerInverse_is_rootBranch i
    have hy : (cornerDiskMap (cornerOrder i) p).1 = rootBranch a b w := by
      rw [← cornerInverse_root, ← hroot, hbranch]
    have hp : projection (cornerDiskMap (cornerOrder i) p) = edgeBandMap k ha hb q.1.1 :=
      hx.symm.trans hq.symm
    have hc : conformalEdgeChart k ha hb hab (rootVertexChart.symm w) =
        bandComplexCoordinate k ha hb q.1.1 := by
      rw [← hq, conformalEdgeChart_apply]
      rfl
    rcases band_value_of_representative k ha hb q.1.1 _ hp with he | he
    · refine ⟨a, b, ?_⟩
      change conformalEdgeChart k ha hb hab (rootVertexChart.symm w) = _
      exact hc.trans (he.trans hy)
    · obtain ⟨c, d, hcd⟩ := seamExchange_rootBranch k a b
      refine ⟨c, d, ?_⟩
      change conformalEdgeChart k ha hb hab (rootVertexChart.symm w) = _
      rw [hc, he, hy, congrFun hcd w]

end Topo.GenusTwo.AnalyticTransitions
