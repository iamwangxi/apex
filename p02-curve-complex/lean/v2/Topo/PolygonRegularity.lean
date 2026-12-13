import Topo.PolygonEdgeChart

/-! The remaining regularity obligation is exactly a chart at the unique vertex. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def singularVertex : Space := projection (vertex 0)

theorem exists_chart_at_nonvertex (x : Space) (hx : x ≠ singularVertex) :
    ∃ e : OpenPartialHomeomorph Space ℂ, x ∈ e.source := by
  obtain ⟨y, rfl⟩ := projection_surjective x
  by_cases hy : ‖y.1‖ < 1
  · let z : InteriorDisk := ⟨y.1, by
      simpa only [Metric.mem_ball, dist_zero_right] using hy⟩
    refine ⟨interiorChart, ?_⟩
    exact interiorChart_contains z
  · have hyle : ‖y.1‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using y.2
    have hyb : y ∈ diskBoundary := le_antisymm hyle (le_of_not_gt hy)
    rw [boundary_eq_edges] at hyb
    obtain ⟨k, t, rfl⟩ := Set.mem_iUnion.mp hyb
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hx (vertex_projection k)
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [edge_one] at hx
      exact hx (vertex_projection (k + 1))
    have ht : (0 : ℝ) < t ∧ (t : ℝ) < 1 :=
      ⟨lt_of_le_of_ne t.2.1 (fun he ↦ ht0 (Subtype.ext he.symm)),
        lt_of_le_of_ne t.2.2 (fun he ↦ ht1 (Subtype.ext he))⟩
    let a : ℝ := t / 2
    let b : ℝ := (t + 1) / 2
    have ha : 0 < a := by dsimp [a]; linarith [ht.1]
    have hb : b < 1 := by dsimp [b]; linarith [ht.2]
    have hab : a < b := by dsimp [a, b]; linarith
    refine ⟨edgeChart k ha hb hab, edgeChart_contains k ha hb hab t ?_ ?_⟩
    · dsimp [a]; linarith [ht.1]
    · dsimp [b]; linarith [ht.2]

theorem chartedSpace_of_vertex_chart (e : OpenPartialHomeomorph Space ℂ)
    (he : singularVertex ∈ e.source) : Nonempty (ChartedSpace ℂ Space) := by
  classical
  have hcharts (x : Space) : ∃ c : OpenPartialHomeomorph Space ℂ, x ∈ c.source := by
    by_cases hx : x = singularVertex
    · exact ⟨e, hx ▸ he⟩
    · exact exists_chart_at_nonvertex x hx
  exact ⟨{
    atlas := Set.range (fun x ↦ Classical.choose (hcharts x))
    chartAt := fun x ↦ Classical.choose (hcharts x)
    mem_chart_source := fun x ↦ Classical.choose_spec (hcharts x)
    chart_mem_atlas := fun x ↦ ⟨x, rfl⟩ }⟩

end Topo.GenusTwo

namespace Topo.GenusTwoInputs
open GenusTwo

/-- Hausdorffness and connectedness are discharged; only the vertex chart remains. -/
theorem polygonRegularity_iff_vertex_chart : PolygonRegularity ↔
    ∃ e : OpenPartialHomeomorph Space ℂ, singularVertex ∈ e.source := by
  constructor
  · rintro ⟨_, _, ⟨C⟩⟩
    let := C
    exact ⟨chartAt ℂ singularVertex, mem_chart_source ℂ singularVertex⟩
  · rintro ⟨e, he⟩
    exact ⟨inferInstance, inferInstance, chartedSpace_of_vertex_chart e he⟩

theorem polygonRegularity_of_vertex_chart (e : OpenPartialHomeomorph Space ℂ)
    (he : singularVertex ∈ e.source) : PolygonRegularity :=
  polygonRegularity_iff_vertex_chart.mpr ⟨e, he⟩

end Topo.GenusTwoInputs
