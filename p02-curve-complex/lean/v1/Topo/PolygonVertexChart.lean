import Topo.PolygonVertexNeighborhood

/-! The vertex chart and unconditional certification of PolygonRegularity. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def vertexChartDomain : Set vertexSquareInterior := vertexInteriorMap ⁻¹' vertexNeighborhood

theorem vertexChartDomain_isOpen : IsOpen vertexChartDomain :=
  vertexNeighborhood_isOpen.preimage vertexInteriorMap_isEmbedding.continuous

instance vertexChartDomain_nonempty : Nonempty vertexChartDomain := by
  obtain ⟨p, hp⟩ := vertexNeighborhood_subset_range singularVertex_mem_neighborhood
  refine ⟨⟨p, ?_⟩⟩
  change vertexInteriorMap p ∈ vertexNeighborhood
  rw [hp]
  exact singularVertex_mem_neighborhood

def vertexChartMap : vertexChartDomain → Space := vertexInteriorMap ∘ Subtype.val
def vertexChartCoordinate : vertexChartDomain → ℝ × ℝ := vertexInteriorCoordinate ∘ Subtype.val

theorem vertexChartMap_range : Set.range vertexChartMap = vertexNeighborhood := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2
  · intro hz
    obtain ⟨p, hp⟩ := vertexNeighborhood_subset_range hz
    refine ⟨⟨p, ?_⟩, hp⟩
    change vertexInteriorMap p ∈ vertexNeighborhood
    rw [hp]
    exact hz

theorem vertexChartMap_isOpenEmbedding : IsOpenEmbedding vertexChartMap := by
  refine ⟨vertexInteriorMap_isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [vertexChartMap_range]
  exact vertexNeighborhood_isOpen

theorem vertexChartCoordinate_isOpenEmbedding : IsOpenEmbedding vertexChartCoordinate :=
  vertexInteriorCoordinate_isOpenEmbedding.comp vertexChartDomain_isOpen.isOpenEmbedding_subtypeVal

def vertexChart : OpenPartialHomeomorph Space ℂ :=
  (vertexChartMap_isOpenEmbedding.toOpenPartialHomeomorph vertexChartMap).symm.trans
    ((vertexChartCoordinate_isOpenEmbedding.toOpenPartialHomeomorph vertexChartCoordinate).transHomeomorph
      Complex.equivRealProdCLM.toHomeomorph.symm)

theorem vertexChart_source : vertexChart.source = vertexNeighborhood := by
  simp [vertexChart, vertexChartMap_range]

theorem vertexChart_contains : singularVertex ∈ vertexChart.source := by
  rw [vertexChart_source]
  exact singularVertex_mem_neighborhood

theorem polygon_chartedSpace : Nonempty (ChartedSpace ℂ Space) :=
  chartedSpace_of_vertex_chart vertexChart vertexChart_contains

instance spaceCharted : ChartedSpace ℂ Space := Classical.choice polygon_chartedSpace

end Topo.GenusTwo

namespace Topo.GenusTwoInputs

/-- M is now a theorem for the fixed eight-edge quotient. -/
theorem polygonRegularity : PolygonRegularity :=
  polygonRegularity_of_vertex_chart GenusTwo.vertexChart GenusTwo.vertexChart_contains

end Topo.GenusTwoInputs
