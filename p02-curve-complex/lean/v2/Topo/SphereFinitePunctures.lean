import Topo.OpenFinitePunctures
import Topo.MarkedSphere
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Finite punctures preserve connectedness of open sphere regions.
The proof uses ordinary stereographic charts and punctured Euclidean balls. -/

noncomputable section
open Set Topology Metric

namespace Topo.FinitePunctures

theorem punctured_ball_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdim : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball c r \ {c}) := by
  let e := OpenPartialHomeomorph.univBall c r
  have hsource : e.source = Set.univ := OpenPartialHomeomorph.univBall_source c r
  have htarget : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  have hzero : e 0 = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have hcont : Continuous e := OpenPartialHomeomorph.continuous_univBall c r
  have heq : e '' ({0} : Set E)ᶜ = Metric.ball c r \ {c} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨htarget ▸ e.map_source (hsource.symm ▸ Set.mem_univ x), ?_⟩
      intro he
      have hi : e x = e 0 := he.trans hzero.symm
      have hxi : x = 0 := e.injOn (hsource.symm ▸ Set.mem_univ x)
        (hsource.symm ▸ Set.mem_univ 0) hi
      exact hx hxi
    · rintro ⟨hy, hyc⟩
      have hyt : y ∈ e.target := htarget.symm ▸ hy
      refine ⟨e.symm y, ?_, e.right_inv hyt⟩
      intro hz
      have he : y = c := (e.right_inv hyt).symm.trans
        ((congrArg e hz).trans hzero)
      exact hyc he
  rw [← heq]
  exact (isConnected_compl_singleton_of_one_lt_rank hdim 0).image e hcont.continuousOn

/-- A charted space over a real normed space of dimension at least two
has arbitrarily small connected punctured neighborhoods. -/
theorem charted_punctured_neighborhoods {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (hdim : 1 < Module.rank ℝ E) :
    PuncturedNeighborhoods M := by
  intro p U hU hpU
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  have hpt : e p ∈ e.target := e.map_source hp
  have ho := e.isOpen_inter_preimage_symm hU
  have hm : e p ∈ e.target ∩ e.symm ⁻¹' U := by
    refine ⟨hpt, ?_⟩
    change e.symm (e p) ∈ U
    rw [e.left_inv hp]
    exact hpU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho (e p) hm
  have hbt : Metric.ball (e p) r ⊆ e.target := fun x hx ↦ (hsub hx).1
  let V := e.symm '' Metric.ball (e p) r
  have hpV : p ∈ V := ⟨e p, Metric.mem_ball_self hr, e.left_inv hp⟩
  refine ⟨V, e.isOpen_image_symm_of_subset_target Metric.isOpen_ball hbt, hpV, ?_, ?_⟩
  · rintro x ⟨y, hy, rfl⟩
    exact (hsub hy).2
  · have heq : V \ {p} = e.symm '' (Metric.ball (e p) r \ {e p}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, he⟩, hxp⟩
        refine ⟨y, ⟨hy, ?_⟩, he⟩
        intro hyp
        have hpx : p = x := (e.left_inv hp).symm.trans ((congrArg e.symm hyp).symm.trans he)
        exact hxp hpx.symm
      · rintro ⟨y, ⟨hy, hyp⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        intro hxp
        have he : y = e p := (e.right_inv (hbt hy)).symm.trans (congrArg e hxp)
        exact hyp he
    rw [heq]
    exact (punctured_ball_connected hdim (e p) hr).image e.symm
      (e.continuousOn_symm.mono (fun _ h ↦ hbt h.1))

end Topo.FinitePunctures

namespace Topo.MarkedSphere

theorem punctured_neighborhoods : FinitePunctures.PuncturedNeighborhoods Space := by
  apply FinitePunctures.charted_punctured_neighborhoods (E := EuclideanSpace ℝ (Fin 2))
  rw [← Module.finrank_eq_rank]
  norm_num

theorem open_connected_sdiff_finite {U s : Set Space}
    (ho : IsOpen U) (hc : IsConnected U) (hs : s.Finite) : IsConnected (U \ s) := by
  letI : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Space
  exact FinitePunctures.connected_sdiff_finite punctured_neighborhoods ho hc hs

end Topo.MarkedSphere
