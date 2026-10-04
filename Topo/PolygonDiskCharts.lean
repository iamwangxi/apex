import Topo.PolygonVertexChart

/-! Restricting the constructed charts gives literal open-disk targets at every point. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

theorem exists_disk_chart_at (x : Space) :
    ∃ (e : OpenPartialHomeomorph Space ℂ) (c : ℂ) (r : ℝ),
      0 < r ∧ x ∈ e.source ∧ e.target = Metric.ball c r := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  have ht : e x ∈ e.target := e.map_source hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) ht
  let f := (e.symm.restr (Metric.ball (e x) r)).symm
  refine ⟨f, e x, r, hr, ?_, ?_⟩
  · have hsrc : e x ∈ (e.symm.restr (Metric.ball (e x) r)).source := by
      rw [OpenPartialHomeomorph.restr_source' _ _ Metric.isOpen_ball]
      exact ⟨ht, by simpa only [Metric.mem_ball, dist_self] using hr⟩
    have hmem := (e.symm.restr (Metric.ball (e x) r)).map_source hsrc
    change e.symm (e x) ∈ f.source at hmem
    rwa [e.left_inv hx] at hmem
  · change (e.symm.restr (Metric.ball (e x) r)).source = Metric.ball (e x) r
    rw [OpenPartialHomeomorph.restr_source' _ _ Metric.isOpen_ball]
    exact Set.inter_eq_right.mpr hball

end Topo.GenusTwo
