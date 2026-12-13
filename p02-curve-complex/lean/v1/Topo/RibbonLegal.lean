import Topo.RibbonDiskDictionary
import Topo.SphereBigon

/-! Legality of the fixed ribbon model: geometric reductions on the original
marked sphere. No identification of loops by enclosed marking sets is used. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

@[simp] theorem retainedGraph_singleton (G : ArcSystem E) (e : E) :
    retainedGraph G {e} = (G.arc e).1 := by
  rw [retainedGraph_eq_arcs]
  simp

@[simp] theorem retainedGraph_pair (G : ArcSystem E) (e f : E) :
    retainedGraph G {e, f} = (G.arc e).1 ∪ (G.arc f).1 := by
  rw [retainedGraph_eq_arcs]
  simp

namespace Certificate
variable {G : ArcSystem E} (C : Certificate G)

/-- The non-loop part of DistinctArcs, with every complementary region tested. -/
def NonloopPairs : Prop :=
  ∀ e f, e ≠ f → C.model.ends e = C.model.ends f → ¬ C.model.Loop e →
    ∀ r, C.model.IsRegion {e, f} r → 0 < Budget.Map.k r

theorem legal_model_loop_iff (e : E) : C.model.Loop e ↔ (G.arc e).Loop := by
  change C.model.tail e = C.model.head e ↔ (G.arc e).ends.card = 1
  rw [← C.model_ends, Budget.Map.ends]
  by_cases h : C.model.tail e = C.model.head e
  · simp [h]
  · simp [h]

/-- Zero combinatorial marking count means no actual marked point in the
realized support, even when deleted edges and restored vertices occur there. -/
theorem realize_no_marks {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hk : Budget.Map.k r = 0) : Disjoint (C.realize r) marks := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨v, rfl⟩
  have hv := (C.realize_marks r v).mp hx
  have hi : Budget.Map.inside r = ∅ := Finset.card_eq_zero.mp hk
  simp only [hi, Finset.notMem_empty] at hv

/-- A maximal singleton-loop region is exactly one Jordan side. -/
theorem loop_region_eq_side
    (H : C.tamedSystem.OpenEdgeLocalFlatness) {e : E}
    {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e} r) (J : JordanSides (G.arc e).1) :
    ∃ b, C.realize r = J.side b := by
  obtain ⟨x, hx⟩ := (C.region_support_connected hr).nonempty
  have hxc : x ∈ (G.arc e).1ᶜ := by
    simpa only [retainedGraph_singleton] using C.realize_subset_complement hr hx
  have hxJ : x ∈ J.side false ∪ J.side true := J.cover.symm ▸ hxc
  have hc := C.component_eq_realize_of_local_flatness H {e} ⟨r, hr⟩ hx
  rw [retainedGraph_singleton] at hc
  rcases hxJ with hxJ | hxJ
  · exact ⟨false, hc.symm.trans (J.component false hxJ)⟩
  · exact ⟨true, hc.symm.trans (J.component true hxJ)⟩

/-- Definition 2.3 excludes every empty singleton-loop region of this same
full-system model. The disc witness is supplied by C2a on the actual circle. -/
theorem model_essential
    (c2a : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hess : ∀ e, MarkedSphere.Essential (G.arc e).1) : C.model.Essential := by
  intro e he r hr
  by_contra hk
  have hk0 : Budget.Map.k r = 0 := by omega
  obtain ⟨w⟩ := (G.arc e).loop_iff_circle.mp ((C.legal_model_loop_iff e).mp he)
  obtain ⟨J⟩ := c2a ⟨w.param, w.continuous⟩ w.injective
  change JordanSides (Set.range w.param) at J
  rw [w.image] at J
  obtain ⟨b, hb⟩ := C.loop_region_eq_side H hr J
  have hno : closure (J.side b) ∩ marks ⊆ (G.arc e).1 := by
    rintro x ⟨hx, hxm⟩
    rw [closure_eq_self_union_frontier, J.boundary] at hx
    rcases hx with hx | hx
    · exact False.elim (Set.disjoint_left.mp (C.realize_no_marks hk0)
        (hb.symm ▸ hx) hxm)
    · exact hx
  exact essential_no_empty_Jordan_side J (hess e) b hno

theorem pair_region_eq_side
    (H : C.tamedSystem.OpenEdgeLocalFlatness) {e f : E}
    {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r)
    (J : JordanSides ((G.arc e).1 ∪ (G.arc f).1)) :
    ∃ b, C.realize r = J.side b := by
  obtain ⟨x, hx⟩ := (C.region_support_connected hr).nonempty
  have hxc : x ∈ ((G.arc e).1 ∪ (G.arc f).1)ᶜ := by
    simpa only [retainedGraph_pair] using C.realize_subset_complement hr hx
  have hxJ : x ∈ J.side false ∪ J.side true := J.cover.symm ▸ hxc
  have hc := C.component_eq_realize_of_local_flatness H {e, f} ⟨r, hr⟩ hx
  rw [retainedGraph_pair] at hc
  rcases hxJ with hxJ | hxJ
  · exact ⟨false, hc.symm.trans (J.component false hxJ)⟩
  · exact ⟨true, hc.symm.trans (J.component true hxJ)⟩

/-- Both sides of two different non-loop classes contain a mark. The proper
homotopy is constructed from the empty Jordan disk, then passed to revised C4i.
This proves more than the boundary-restricted non-loop part of DistinctArcs. -/
theorem nonloop_pair_positive
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e)))
    {e f : E} (hef : e ≠ f) (hends : C.model.ends e = C.model.ends f)
    (he : ¬ C.model.Loop e)
    {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r) : 0 < Budget.Map.k r := by
  by_contra hk
  have hk0 : Budget.Map.k r = 0 := by omega
  have hn : ¬ (G.arc e).Loop := mt (C.legal_model_loop_iff e).mpr he
  have hends' : (G.arc e).ends = (G.arc f).ends := by simpa using hends
  have hnf : ¬ (G.arc f).Loop := by
    change ¬ (G.arc f).ends.card = 1
    rw [← hends']
    exact hn
  obtain ⟨a⟩ := (G.arc e).nonloop_iff_segment.mp hn
  obtain ⟨b⟩ := (G.arc f).nonloop_iff_segment.mp hnf
  obtain ⟨b, hf, hl⟩ := a.align b hends'
  have hd : Disjoint ((G.arc e).1 \ marks) ((G.arc f).1 \ marks) := G.disjoint e f hef
  obtain ⟨j, hj, hJ⟩ := a.union_circle b hf hl hd
  obtain ⟨J⟩ := c2a j hj
  rw [hJ] at J
  obtain ⟨c, hc⟩ := C.pair_region_eq_side H hr J
  have hno : Disjoint (J.side c) marks := hc ▸ C.realize_no_marks hk0
  have hh := J.empty_segment_homotopy c a b hf hl hd hno
  have hi := c4i _ _ a b hf hl hh
  exact hef (hinj ((ArcClass.mk_eq_iff _ _).mpr hi))

theorem model_nonloopPairs
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e))) : C.NonloopPairs :=
  fun _ _ hef hends he _ hr ↦ C.nonloop_pair_positive c2a c4i H hinj hef hends he hr

end Certificate

/-- The face labels enforce distinct actual ambient-isotopy classes. -/
theorem face_arcSystem_injective {s : Finset MarkedSphere.Vertex}
    {G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s}}
    (hclass : ∀ e, ArcClass.mk (G.arc e) = e.1.1) :
    Function.Injective (fun e ↦ ArcClass.mk (G.arc e)) := by
  intro e f h
  dsimp only at h
  rw [hclass e, hclass f] at h
  exact Subtype.ext (Subtype.ext h)

set_option maxHeartbeats 1000000 in
-- Transport of decidable equality on the concrete nested face subtype costs extra elaboration.
/-- The singleton-loop and non-loop-pair obligations are proved for one
fixed certificate, retaining its PL proof for the C1e invocation. -/
theorem face_essential_and_nonloop_pairs
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (s : Finset MarkedSphere.Vertex) (hs : MarkedSphere.IsFace s) :
    ∃ G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s},
      ∃ C : Certificate G,
        (∀ e, ArcClass.mk (G.arc e) = e.1.1) ∧ C.model.Essential ∧ C.NonloopPairs := by
  obtain ⟨G, hclass, hess⟩ := face_arcSystem s hs
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  have H := c1e _ C.tamedSystem hPL
  refine ⟨G, C, hclass, ?_, ?_⟩
  · convert C.model_essential c2a H hess using 1
  · exact C.model_nonloopPairs c2a c4i H (face_arcSystem_injective hclass)

end Topo.RealRibbon
