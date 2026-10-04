import Topo.PLRegionArcAccess
import Topo.FinitePLSupports

/-! New marked arcs inside actual complementary regions, with no arc
existence input beyond the already proved project geometry. -/

noncomputable section
open Set Topology

namespace Topo.MarkedComplementArcExistence
open MarkedSphere ClassicalInputs RealRibbon Topo.OpenEdgeFlatness PLRegionArcAccess

theorem closure_remove_marks {U : Set Space} (hU : IsOpen U) :
    closure (U \ marks) = closure U := by
  apply Set.Subset.antisymm (closure_mono Set.sdiff_subset)
  apply closure_minimal _ isClosed_closure
  intro x hx
  rw [mem_closure_iff]
  intro W hW hxW
  let j := centralChart x
  have hj := centralChart_openEmbedding x
  have hj0 : j 0 = x := centralChart_zero x
  have hopen : IsOpen (j ⁻¹' (W ∩ U)) := (hW.inter hU).preimage hj.continuous
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0
    (by change j 0 ∈ W ∩ U; rw [hj0]; exact ⟨hxW, hx⟩)
  have hfinite : (j ⁻¹' marks).Finite := Set.Finite.preimage hj.injective.injOn marks_finite
  have hinf : (Metric.ball (0 : ℂ) r).Infinite :=
    infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 hr)
  obtain ⟨z, hz, hzm⟩ := hinf.exists_notMem_finite hfinite
  exact ⟨j z, (hball hz).1, (hball hz).2, hzm⟩

theorem component_remove_marks {Z U : Set Space} (hU : IsOpen U) (hc : IsConnected U)
    (hUZ : U ⊆ Zᶜ) (hcomponent : ∀ y ∈ U, connectedComponentIn Zᶜ y = U) :
    ∀ y ∈ U \ marks, connectedComponentIn (Z ∪ marks)ᶜ y = U \ marks := by
  intro y hy
  have hsub : U \ marks ⊆ (Z ∪ marks)ᶜ := by
    intro z hz
    rintro (hZ | hm)
    · exact hUZ hz.1 hZ
    · exact hz.2 hm
  apply Set.Subset.antisymm
  · intro z hz
    have hm := connectedComponentIn_mono y
      (show (Z ∪ marks)ᶜ ⊆ Zᶜ from fun z hz hZ ↦ hz (Or.inl hZ)) hz
    rw [hcomponent y hy.1] at hm
    exact ⟨hm, fun hmark ↦ connectedComponentIn_subset (Z ∪ marks)ᶜ y hz (Or.inr hmark)⟩
  · exact (open_connected_sdiff_finite hU hc marks_finite).isPreconnected.subset_connectedComponentIn hy hsub

/-- Any two different marked points in the closure of a PL graph region
can be joined by a marked segment whose interior lies in that region. -/
theorem essential_arc_in_region {E : Type} [Fintype E] (G : ArcSystem E)
    (hG : G.vertices = usedMarks G Finset.univ) (hPL : ∀ e, OctahedralPL (G.arc e).1)
    {U : Set Space} (hU : IsOpen U) (hc : IsConnected U) (hUG : U ⊆ G.graphᶜ)
    (hcomponent : ∀ y ∈ U, connectedComponentIn G.graphᶜ y = U)
    (c2b : ArcNonseparation) (p q : Mark) (hpq : p ≠ q)
    (hp : mark p ∈ closure U) (hq : mark q ∈ closure U) :
    ∃ a : EssentialArc, a.1.ends = {p, q} ∧ a.1.interior ⊆ U := by
  have hclosed : IsClosed marks := marks_finite.isClosed
  have hV : IsOpen (U \ marks) := hU.sdiff hclosed
  have hcV := open_connected_sdiff_finite hU hc marks_finite
  have hcomp := component_remove_marks hU hc hUG hcomponent
  have hpV : mark p ∈ closure (U \ marks) := by rwa [closure_remove_marks hU]
  have hqV : mark q ∈ closure (U \ marks) := by rwa [closure_remove_marks hU]
  obtain ⟨f, hf, hf0, hf1, hfin⟩ := arc_between_component_boundary_points
    (FinitePLSupports.graph_and_marks_PL G hG hPL) hV hcV hcomp (mark p) (mark q)
    (fun h ↦ hpq (mark_injective h)) hpV hqV
    (fun h ↦ h.2 (Set.mem_range_self p)) (fun h ↦ h.2 (Set.mem_range_self q))
  let w : SegmentWitness (Set.range f) := {
    first := p
    last := q
    distinct := hpq
    param := f
    continuous := f.continuous
    injective := hf
    image := rfl
    start := hf0
    finish := hf1
    avoids := fun t ht0 ht1 ↦ (hfin t ht0 ht1).2 }
  let a : Arc := ⟨Set.range f, Or.inl ⟨w⟩⟩
  have hess : Essential a.1 := nonloop_essential (arcNonseparation_to_sphere c2b) a
    (a.nonloop_iff_segment.mpr ⟨w⟩)
  refine ⟨⟨a, hess⟩, w.endpoints, ?_⟩
  rintro x ⟨⟨t, rfl⟩, hm⟩
  apply (hfin t ?_ ?_).1
  · intro ht
    exact hm (by rw [ht, hf0]; exact Set.mem_range_self p)
  · intro ht
    exact hm (by rw [ht, hf1]; exact Set.mem_range_self q)

end Topo.MarkedComplementArcExistence
