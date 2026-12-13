import Topo.OpenEdgeSectors

/-! C1e is proved directly from the finite radial PL support and arc embeddings. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute

/-- Transport the two explicit angular sectors to the actual sphere. -/
theorem local_sides_of_two_rays {E : Type} [Fintype E] (G : ArcSystem E)
    (e : E) (x : Space) {j : ℂ → Space} (hj : IsOpenEmbedding j) (hj0 : j 0 = x)
    {R : ℝ} (hR : 0 < R) {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
    (hgraph : ∀ z, ‖z‖ ≤ R → (j z ∈ G.graph ↔ z ∈ ray u R ∪ ray v R)) :
    Nonempty (OpenEdgeLocalSides G e x) := by
  obtain ⟨s, hs0, hs1, hsv⟩ := angular_split hu hv huv
  refine ⟨{
    neighborhood := j '' Metric.ball 0 R
    open_neighborhood := hj.isOpenMap _ Metric.isOpen_ball
    mem_neighborhood := ⟨0, by simpa using hR, hj0⟩
    flank := fun b ↦ j '' sector u R s b
    flank_preconnected := fun b ↦ (sector_preconnected u R s b).image j hj.continuous.continuousOn
    flank_subset := ?_
    cover := ?_
    axis_closure := ?_ }⟩
  · intro b y hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hs := sector_subset hu hs0 hs1 hsv b hz
    have hzR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hs.1
    exact ⟨⟨z, hs.1, rfl⟩, fun hg ↦ hs.2 ((hgraph z hzR.le).mp hg)⟩
  · rintro y ⟨⟨z, hz, rfl⟩, hzG⟩
    have hzR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hzray : z ∉ ray u R ∪ ray v R := fun hr ↦ hzG ((hgraph z hzR.le).mpr hr)
    rcases sector_cover hu hs0 hs1 hsv hR ⟨hz, hzray⟩ with hf | ht
    · exact Or.inl ⟨z, hf, rfl⟩
    · exact Or.inr ⟨z, ht, rfl⟩
  · intro y hy ⟨z, hz, hzy⟩ b
    have hzR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hzG : j z ∈ G.graph := hzy.symm ▸ Or.inl (mem_iUnion.mpr ⟨e, hy.1⟩)
    have hzray := (hgraph z hzR.le).mp hzG
    have hzcl : z ∈ closure (sector u R s b) := by
      rcases hzray with ⟨r, hr, he⟩ | ⟨r, hr, he⟩
      · have hrR : r < R := by
          rw [he, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1] at hzR
          exact hzR
        rw [he]
        exact (sector_axis_closure hs0 hs1 hsv hR hr.1 hrR b).1
      · have hrR : r < R := by
          rw [he, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr.1] at hzR
          exact hzR
        rw [he]
        exact (sector_axis_closure hs0 hs1 hsv hR hr.1 hrR b).2
    exact hj.continuous.continuousOn.image_closure ⟨z, hzcl, hzy⟩

/-- Every finite OctahedralPL arc system has unlabelled local sides at every
open-edge point, without an additional classical input. -/
theorem openEdgeLocalFlatness : OpenEdgeLocalFlatnessTheorem := by
  intro E _ G hPL e x hx
  obtain ⟨U, hU, hxU, _hmarks, hGU⟩ := isolate_open_edge G e hx
  obtain ⟨V, hV, hxV, F, hF, hdir⟩ := pl_directions_near (G.arc e).1 (hPL e) x
  obtain ⟨P⟩ := arc_innerParam (G.arc e) hx
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  obtain ⟨R, hR, u, v, hu, hv, huv, hlocal⟩ := two_ray_germ P
    (centralChart_openEmbedding x) (centralChart_zero x) hW hxW hF
    (fun z hz hm ↦ hdir z hz ⟨hm.1, hm.2.2⟩)
  apply local_sides_of_two_rays G e x (centralChart_openEmbedding x)
    (centralChart_zero x) hR hu hv huv
  intro z hz
  have hzU := (hlocal z hz).1.1
  have hEq : centralChart x z ∈ G.graph ↔ centralChart x z ∈ (G.arc e).1 := by
    constructor
    · intro hg
      exact (hGU ▸ (show centralChart x z ∈ G.graph ∩ U from ⟨hg, hzU⟩)).1
    · intro he
      exact Or.inl (mem_iUnion.mpr ⟨e, he⟩)
  exact hEq.trans (hlocal z hz).2

end Topo.OpenEdgeFlatness
