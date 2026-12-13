import Topo.ObjectFaceDegree
import Topo.JordanRegionDisk

/-! Actual complementary components of a loop or parallel-edge object.
The restricted C3 calculation is transported to the original sphere. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

def RealObject (G : ArcSystem E) (Q : Finset E) : Prop :=
  (∃ e, (G.arc e).Loop ∧ Q = {e}) ∨
    ∃ e ∈ Q, ¬ (G.arc e).Loop ∧ 2 ≤ Q.card ∧
      ∀ f ∈ Q, (G.arc f).ends = (G.arc e).ends

def ComponentBoundaryShape (G : ArcSystem E) (Q : Finset E) (U : Set Space) : Prop :=
  (∃ e, (G.arc e).Loop ∧ Q = {e} ∧ frontier U = (G.arc e).1) ∨
    ∃ e f, e ≠ f ∧ ¬ (G.arc e).Loop ∧ (G.arc e).ends = (G.arc f).ends ∧
      e ∈ Q ∧ f ∈ Q ∧ frontier U = (G.arc e).1 ∪ (G.arc f).1

structure ObjectGeometry (G : ArcSystem E) (Q : Finset E) : Prop where
  separates : ∃ U V : Components (retainedGraph G Q)ᶜ, U ≠ V
  boundary : ∀ U : Components (retainedGraph G Q)ᶜ,
    IsOpen U.1 ∧ ComponentBoundaryShape G Q U.1 ∧ Nonempty (JordanRegionWitness U.1)

theorem restricted_full_graph (G : ArcSystem E) (Q : Finset E) :
    retainedGraph (restrict G Q) Finset.univ = retainedGraph G Q := by
  rw [retainedGraph_eq_arcs, retainedGraph_eq_arcs]
  ext x
  simp [restrict]

theorem singleton_graph (G : ArcSystem E) (e : E) :
    retainedGraph G {e} = (G.arc e).1 := by simp [retainedGraph_eq_arcs]

theorem usedMarks_of_equal_ends (G : ArcSystem E) (e : E)
    (hall : ∀ f, (G.arc f).ends = (G.arc e).ends) :
    usedMarks G Finset.univ = (G.arc e).ends := by
  ext v
  simp only [usedMarks, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨fun ⟨f, hf⟩ ↦ hall f ▸ hf, fun hv ↦ ⟨e, hv⟩⟩

namespace Certificate
variable {G : ArcSystem E} (C : Certificate G)

@[simp] theorem tamed_arc_ends (e : E) : (C.tamedSystem.arc e).ends = (G.arc e).ends :=
  Arc.map_ends _ _

theorem face_frontier_pair (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (f : Fin C.faceCount) {e g : E} (he : C.complement.faceEdges f = {e, g}) :
    frontier (C.face f) = (G.arc e).1 ∪ (G.arc g).1 := by
  have hf := C.complement.face_frontier_eq_edges C.tamed_tight H f
  rw [he] at hf
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.biUnion_insert,
    Set.biUnion_singleton] at hf
  have hp := congrArg (fun s : Set Space ↦ C.motion.slice 1 ⁻¹' s) hf
  rw [(C.motion.slice 1).preimage_frontier, Set.preimage_union] at hp
  change frontier (C.face f) =
    C.motion.slice 1 ⁻¹' (C.motion.slice 1 '' (G.arc e).1) ∪
    C.motion.slice 1 ⁻¹' (C.motion.slice 1 '' (G.arc g).1) at hp
  simpa only [(C.motion.slice 1).injective.preimage_image] using hp

end Certificate

namespace JordanSides
variable {Z : Set Space} (J : ClassicalInputs.JordanSides Z)

def componentEquiv : Bool ≃ Components Zᶜ :=
  Equiv.ofBijective (fun b ↦ ⟨J.side b, by
    obtain ⟨x, hx⟩ := (J.connected_side b).nonempty
    exact ⟨x, J.side_subset_complement b hx, J.component b hx⟩⟩)
    ⟨by
      intro b c he
      by_contra hbc
      have hc : c = !b := by cases b <;> cases c <;> simp_all
      obtain ⟨x, hx⟩ := (J.connected_side b).nonempty
      have hs : J.side b = J.side c := congrArg Subtype.val he
      exact Set.disjoint_left.mp (J.side_disjoint_other b) hx (hc ▸ hs ▸ hx), by
      rintro ⟨U, x, hx, hU⟩
      have hxc : x ∈ J.side false ∪ J.side true := J.cover.symm ▸ hx
      rcases hxc with h | h
      · exact ⟨false, Subtype.ext ((J.component false h).symm.trans hU)⟩
      · exact ⟨true, Subtype.ext ((J.component true h).symm.trans hU)⟩⟩

@[simp] theorem componentEquiv_set (b : Bool) : (JordanSides.componentEquiv J b).1 = J.side b := rfl

end JordanSides

theorem loop_object_geometry (c2 : JordanSchoenflies) (G : ArcSystem E) (e : E)
    (hl : (G.arc e).Loop) : ObjectGeometry G {e} := by
  obtain ⟨w⟩ := (G.arc e).loop_iff_circle.mp hl
  let c : C(Circle, Space) := ⟨w.param, w.continuous⟩
  obtain ⟨J⟩ := c2 c w.injective
  have hz : Set.range c = (G.arc e).1 := w.image
  let D : Bool ≃ Components (retainedGraph G {e})ᶜ :=
    (JordanSides.componentEquiv J).trans (componentsCongr (by rw [singleton_graph, hz]))
  have hd (b : Bool) : (D b).1 = J.side b := by
    simp only [D, Equiv.trans_apply, componentsCongr_set, JordanSides.componentEquiv_set]
  refine ⟨⟨D false, D true, fun he ↦ Bool.false_ne_true (D.injective he)⟩, ?_⟩
  intro U
  obtain ⟨b, rfl⟩ := D.surjective U
  rw [hd]
  refine ⟨J.open_side b, Or.inl ⟨e, hl, rfl, (J.boundary b).trans hz⟩, ?_⟩
  exact ⟨⟨c, w.injective, (J.boundary b).symm, J.diskPatch b,
    J.interior_closure_side b⟩⟩

theorem loop_component_count (c2 : JordanSchoenflies) (G : ArcSystem E) (e : E)
    (hl : (G.arc e).Loop) : Nonempty (Bool ≃ Components (retainedGraph G {e})ᶜ) := by
  obtain ⟨w⟩ := (G.arc e).loop_iff_circle.mp hl
  let c : C(Circle, Space) := ⟨w.param, w.continuous⟩
  obtain ⟨J⟩ := c2 c w.injective
  have hz : Set.range c = (G.arc e).1 := w.image
  exact ⟨(JordanSides.componentEquiv J).trans
    (componentsCongr (by rw [singleton_graph, hz]))⟩

theorem bundle_certificate_face_count (G : ArcSystem E) (Q : Finset E)
    (e : E) (he : e ∈ Q) (hl : ¬ (G.arc e).Loop)
    (hall : ∀ f ∈ Q, (G.arc f).ends = (G.arc e).ends)
    (C : Certificate (restrict G Q)) : C.faceCount = Q.card := by
  let a : {f : E // f ∈ Q} := ⟨e, he⟩
  have hal : ∀ f, (C.tamedSystem.arc f).ends = (C.tamedSystem.arc a).ends := by
    intro f
    simp only [C.tamed_arc_ends]
    exact hall f.1 f.2
  obtain ⟨w⟩ := (G.arc e).nonloop_iff_segment.mp hl
  have hc : IsConnected C.tamedSystem.graph := by
    haveI : Nonempty {f : E // f ∈ Q} := ⟨a⟩
    apply common_endpoint_connected C.tamedSystem C.tamed_tight w.first
    intro f
    rw [hal f, C.tamed_arc_ends]
    change w.first ∈ (G.arc e).ends
    simp only [Arc.ends, w.endpoints, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hv : C.tamedSystem.vertices.card = 2 := by
    rw [C.tamed_tight, usedMarks_of_equal_ends C.tamedSystem a hal, C.tamed_arc_ends]
    change (endpoints (G.arc e).1).card = 2
    rw [w.endpoints, Finset.card_pair w.distinct]
  have hcard : Fintype.card {f : E // f ∈ Q} = Q.card := Fintype.card_coe Q
  have hf := C.complement.two_vertex_face_count hc hv
  simpa only [Fintype.card_fin, hcard] using hf

/-- Exact m-component count; Jordan and local-flatness are unnecessary for
this counting statement, because C3 already charts the actual open faces. -/
theorem bundle_component_count (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (G : ArcSystem E) (Q : Finset E)
    (e : E) (he : e ∈ Q) (hl : ¬ (G.arc e).Loop)
    (hall : ∀ f ∈ Q, (G.arc f).ends = (G.arc e).ends) :
    Nonempty (Fin Q.card ≃ Components (retainedGraph G Q)ᶜ) := by
  obtain ⟨C⟩ := certificate_exists c1 c1r c3 (restrict G Q)
  have hn := bundle_certificate_face_count G Q e he hl hall C
  exact ⟨(Equiv.cast (congrArg Fin hn.symm)).trans
    (C.componentEquiv.trans (componentsCongr (by rw [restricted_full_graph G Q])))⟩

theorem bundle_object_geometry (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (G : ArcSystem E) (Q : Finset E)
    (e : E) (he : e ∈ Q) (hl : ¬ (G.arc e).Loop) (hm : 2 ≤ Q.card)
    (hall : ∀ f ∈ Q, (G.arc f).ends = (G.arc e).ends) : ObjectGeometry G Q := by
  let A := restrict G Q
  let a : {f : E // f ∈ Q} := ⟨e, he⟩
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 A
  have H := c1e _ C.tamedSystem hPL
  have hal : ∀ f, (C.tamedSystem.arc f).ends = (C.tamedSystem.arc a).ends := by
    intro f
    simp only [C.tamed_arc_ends]
    exact hall f.1 f.2
  have hnl : ∀ f, ¬ (C.tamedSystem.arc f).Loop := by
    intro f
    change (C.tamedSystem.arc f).ends.card ≠ 1
    rw [hal f, C.tamed_arc_ends]
    exact hl
  obtain ⟨w⟩ := (G.arc e).nonloop_iff_segment.mp hl
  have hc : IsConnected C.tamedSystem.graph := by
    haveI : Nonempty {f : E // f ∈ Q} := ⟨a⟩
    apply common_endpoint_connected C.tamedSystem C.tamed_tight w.first
    intro f
    rw [hal f, C.tamed_arc_ends]
    change w.first ∈ (G.arc e).ends
    simp only [Arc.ends, w.endpoints, Finset.mem_insert, Finset.mem_singleton, true_or]
  have hv : C.tamedSystem.vertices.card = 2 := by
    rw [C.tamed_tight, usedMarks_of_equal_ends C.tamedSystem a hal, C.tamed_arc_ends]
    change (G.arc e).ends.card = 2
    change (endpoints (G.arc e).1).card = 2
    rw [w.endpoints, Finset.card_pair w.distinct]
  have hcard : Fintype.card {f : E // f ∈ Q} = Q.card := Fintype.card_coe Q
  have hfaces : C.faceCount = Q.card := by
    have hf := C.complement.two_vertex_face_count hc hv
    simpa only [Fintype.card_fin, hcard] using hf
  let D : Fin C.faceCount ≃ Components (retainedGraph G Q)ᶜ :=
    C.componentEquiv.trans (componentsCongr (by rw [restricted_full_graph]))
  have hd (f : Fin C.faceCount) : (D f).1 = C.face f := by
    simp only [D, Equiv.trans_apply, componentsCongr_set, Certificate.componentEquiv_set]
  let f0 : Fin C.faceCount := ⟨0, by omega⟩
  let f1 : Fin C.faceCount := ⟨1, by omega⟩
  refine ⟨⟨D f0, D f1, fun h ↦ ?_⟩, ?_⟩
  · have hh := congrArg Fin.val (D.injective h)
    exact (by norm_num : (0 : ℕ) ≠ 1) hh
  · intro U
    obtain ⟨f, rfl⟩ := D.surjective U
    rw [hd]
    obtain ⟨i, j, hij, hedge⟩ := C.complement.two_vertex_face_edges C.tamed_tight
      hc hv hnl (by omega) (fun i j ↦ (hal i).trans (hal j).symm) f
    have hfront := C.face_frontier_pair H f hedge
    have hends : (G.arc i.1).ends = (G.arc j.1).ends :=
      (hall i.1 i.2).trans (hall j.1 j.2).symm
    have hli : ¬ (G.arc i.1).Loop := by
      change (G.arc i.1).ends.card ≠ 1
      rw [hall i.1 i.2]
      exact hl
    have hne : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    obtain ⟨c, hi, hr⟩ := two_arcs_jordan G hne hli hends
    refine ⟨C.face_open f, Or.inr ⟨i.1, j.1, hne, hli, hends, i.2, j.2, hfront⟩, ?_⟩
    exact jordan_region_witness c2 (C.face_open f) (C.face_connected f) c hi
      (hr.trans hfront.symm)

theorem real_object_geometry (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (G : ArcSystem E) (Q : Finset E) (ho : RealObject G Q) :
    ObjectGeometry G Q := by
  rcases ho with ⟨e, hl, rfl⟩ | ⟨e, he, hl, hm, hall⟩
  · exact loop_object_geometry c2 G e hl
  · exact bundle_object_geometry c1 c1r c3 c1e c2 G Q e he hl hm hall

end Topo.RealRibbon
