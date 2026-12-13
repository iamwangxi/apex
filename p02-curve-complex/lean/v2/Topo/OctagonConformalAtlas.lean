import Topo.OctagonConformalEdgeCharts

/-! A concrete atlas of identity face charts, inversion edge charts and a fourth-root vertex chart.
Analytic compatibility of the whole atlas is a separate, still unproved obligation. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.HolomorphicCoordinates

def conformalAtlas : Set (OpenPartialHomeomorph Space ℂ) :=
  {e | e = interiorChart ∨ e = rootVertexChart ∨
    ∃ (k : Fin 8) (a b : ℝ) (ha : 0 < a) (hb : b < 1) (hab : a < b),
      e = conformalEdgeChart k ha hb hab}

theorem exists_conformalAtlas_chart (x : Space) :
    ∃ e ∈ conformalAtlas, x ∈ e.source := by
  by_cases hx : x = singularVertex
  · exact ⟨rootVertexChart, Or.inr (Or.inl rfl), hx ▸ rootVertexChart_contains⟩
  obtain ⟨y, rfl⟩ := projection_surjective x
  by_cases hy : ‖y.1‖ < 1
  · let z : InteriorDisk := ⟨y.1, by
      simpa only [Metric.mem_ball, dist_zero_right] using hy⟩
    exact ⟨interiorChart, Or.inl rfl, interiorChart_contains z⟩
  have hyle : ‖y.1‖ ≤ 1 := by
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
  refine ⟨conformalEdgeChart k ha hb hab,
    Or.inr (Or.inr ⟨k, a, b, ha, hb, hab, rfl⟩),
    conformalEdgeChart_contains k ha hb hab t ?_ ?_⟩
  · dsimp [a]; linarith [ht.1]
  · dsimp [b]; linarith [ht.2]

/-- Explicit atlas data; this definition makes no claim about analytic compatibility. -/
def conformalChartedSpace : ChartedSpace ℂ Space where
  atlas := conformalAtlas
  chartAt x := Classical.choose (exists_conformalAtlas_chart x)
  mem_chart_source x := (Classical.choose_spec (exists_conformalAtlas_chart x)).2
  chart_mem_atlas x := (Classical.choose_spec (exists_conformalAtlas_chart x)).1

end Topo.GenusTwo.HolomorphicCoordinates
