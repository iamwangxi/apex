import Topo.ObjectGeometry
import Topo.BudgetFiniteness

/-! Discharge RibbonBudget ObjectPlanarity on the fixed full-system model, and expose
actual Jordan disk witnesses for its gaps and good faces. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

theorem model_loop_iff (e : E) : C.model.Loop e ↔ (G.arc e).Loop := by
  constructor
  · intro h
    change (G.arc e).ends.card = 1
    rw [← C.model_ends, Budget.Map.ends]
    change C.model.tail e = C.model.head e at h
    simp [h]
  · intro h
    by_contra hn
    have hc := C.model.ends_card hn
    rw [C.model_ends] at hc
    change (G.arc e).ends.card = 1 at h
    omega

theorem object_is_real (o : C.model.Object) : RealObject G o.1 := by
  rcases o.2 with ⟨e, hl, he⟩ | ⟨e, hl, hm, he⟩
  · exact Or.inl ⟨e, (C.model_loop_iff e).mp hl, he⟩
  · refine Or.inr ⟨e, ?_, (C.model_loop_iff e).not.mp hl, ?_, ?_⟩
    · simp [he]
    · simpa only [he] using hm
    · intro f hf
      have h := (C.model.mem_family e f).mp (he ▸ hf)
      simpa only [C.model_ends] using h

theorem boundary_eq_of_frontier (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) (S : Finset E) (hS : S ⊆ Q)
    (hfront : frontier (C.realize r) = ⋃ e ∈ (S : Set E), (G.arc e).1) :
    C.model.boundary Q r = S := by
  ext e
  obtain ⟨x, hx⟩ := (arc_interior_connected (G.arc e)).nonempty
  constructor
  · intro hb
    have he := (Finset.mem_filter.mp hb).1
    have hcl := (C.edge_closure_realize_iff H hr he hx).mpr hb
    have hfr : x ∈ frontier (C.realize r) := ⟨hcl, by
      intro hi
      exact C.realize_subset_complement hr (interior_subset hi)
        (by rw [retainedGraph_eq_arcs]; exact Set.mem_iUnion₂.mpr ⟨e, he, hx.1⟩)⟩
    rw [hfront] at hfr
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hfr
    have hej : e = j := by
      by_contra hn
      exact Set.disjoint_left.mp (G.disjoint e j hn) hx ⟨hxj, hx.2⟩
    exact hej.symm ▸ hj
  · intro he
    apply (C.edge_closure_realize_iff H hr (hS he) hx).mp
    apply frontier_subset_closure
    rw [hfront]
    exact Set.mem_iUnion₂.mpr ⟨e, he, hx.1⟩

theorem object_planarity (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness) :
    C.model.ObjectPlanarity := by
  have geo (o : C.model.Object) : ObjectGeometry G o.1 :=
    real_object_geometry c1 c1r c3 c1e c2 G o.1 (C.object_is_real o)
  constructor
  · intro o
    obtain ⟨U, V, hUV⟩ := (geo o).separates
    let D := C.dictionaryOfLocalFlatness H o.1
    refine ⟨(D.symm U).1, (D.symm V).1, (D.symm U).2, (D.symm V).2, ?_⟩
    intro he
    exact hUV (D.symm.injective (Subtype.ext he))
  · intro o r hr
    have hgeo := (geo o).boundary (C.dictionaryOfLocalFlatness H o.1 ⟨r, hr⟩)
    have hd := C.dictionaryOfLocalFlatness_realize H o.1 ⟨r, hr⟩
    rw [hd] at hgeo
    rcases hgeo.2.1 with ⟨e, hl, ho, hf⟩ | ⟨e, f, hne, hl, hef, he, hfo, hf⟩
    · left
      refine ⟨e, (C.model_loop_iff e).mpr hl, ho, ?_⟩
      apply C.boundary_eq_of_frontier H hr {e}
      · rw [ho]
      · simpa using hf
    · right
      refine ⟨e, f, hne, (C.model_loop_iff e).not.mpr hl, ?_, he, hfo, ?_⟩
      · simpa only [C.model_ends] using hef
      · apply C.boundary_eq_of_frontier H hr {e, f}
        · simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
          exact ⟨he, hfo⟩
        · simpa using hf

theorem spherical (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness) :
    C.model.Spherical := by
  obtain ⟨hr, hv, hs, hf, hc, he⟩ := C.model_structure
  exact ⟨hr, hv, hs, hf, hc, he, C.object_planarity c1 c1r c3 c1e c2 H⟩

theorem bundle_mu_eq_card (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (o : C.model.Object) (e : E) (hl : ¬ C.model.Loop e)
    (ho : o.1 = C.model.family e) : C.model.mu o = o.1.card := by
  have he : e ∈ o.1 := by simp [ho]
  have hall : ∀ f ∈ o.1, (G.arc f).ends = (G.arc e).ends := by
    intro f hf
    have h := (C.model.mem_family e f).mp (ho ▸ hf)
    simpa only [C.model_ends] using h
  obtain ⟨D⟩ := bundle_component_count c1 c1r c3 G o.1 e he
    ((C.model_loop_iff e).not.mp hl) hall
  let K : (C.model.gaps o) ≃ C.complement.Regions o.1 :=
    Equiv.subtypeEquivRight (fun r ↦ C.model.mem_gaps o r)
  have hc := Fintype.card_congr (K.trans ((C.dictionaryOfLocalFlatness H o.1).trans D.symm))
  change (C.model.gaps o).card = o.1.card
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

theorem gap_jordan_witness (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) : Nonempty (JordanRegionWitness (C.realize g.atoms)) := by
  have geo := real_object_geometry c1 c1r c3 c1e c2 G g.owner.1 (C.object_is_real g.owner)
  have hg := (geo.boundary (C.dictionaryOfLocalFlatness H g.owner.1 ⟨g.atoms, g.region⟩)).2.2
  have hd := C.dictionaryOfLocalFlatness_realize H g.owner.1 ⟨g.atoms, g.region⟩
  rw [hd] at hg
  exact hg

theorem gap_frontier_eq_boundary_arcs (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) : frontier (C.realize g.atoms) =
      ⋃ e ∈ (C.model.boundary g.owner.1 g.atoms : Set E), (G.arc e).1 := by
  have geo := real_object_geometry c1 c1r c3 c1e c2 G g.owner.1 (C.object_is_real g.owner)
  have hg := (geo.boundary (C.dictionaryOfLocalFlatness H g.owner.1 ⟨g.atoms, g.region⟩)).2.1
  have hd := C.dictionaryOfLocalFlatness_realize H g.owner.1 ⟨g.atoms, g.region⟩
  rw [hd] at hg
  rcases hg with ⟨e, hl, ho, hf⟩ | ⟨e, f, hne, hl, heq, he, hfo, hf⟩
  · have hb : C.model.boundary g.owner.1 g.atoms = {e} :=
      C.boundary_eq_of_frontier H g.region {e} (by rw [ho]) (by simpa using hf)
    simpa only [hb, Finset.coe_singleton, Set.biUnion_singleton] using hf
  · have hb : C.model.boundary g.owner.1 g.atoms = {e, f} :=
      C.boundary_eq_of_frontier H g.region {e, f}
        (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]; exact ⟨he, hfo⟩)
        (by simpa using hf)
    simpa only [hb, Finset.coe_insert, Finset.coe_singleton,
      Set.biUnion_insert, Set.biUnion_singleton] using hf

theorem gap_boundary_mark_iff (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) (v : Mark) :
    mark v ∈ frontier (C.realize g.atoms) ↔ v ∈ C.model.X g.owner.1 g.atoms := by
  rw [C.gap_frontier_eq_boundary_arcs c1 c1r c3 c1e c2 H]
  change _ ↔ v ∈ C.model.used (C.model.boundary g.owner.1 g.atoms)
  rw [C.model_used]
  simp only [Set.mem_iUnion, Finset.mem_coe, usedMarks, Finset.mem_biUnion,
    Arc.ends, mem_endpoints, exists_prop]

theorem gap_boundary_marks_once (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) : ∃ W : JordanRegionWitness (C.realize g.atoms),
      ∀ v ∈ C.model.X g.owner.1 g.atoms, ∃! z : Circle, W.circle z = mark v := by
  obtain ⟨W⟩ := C.gap_jordan_witness c1 c1r c3 c1e c2 H g
  exact ⟨W, fun v hv ↦ W.mark_once v
    ((C.gap_boundary_mark_iff c1 c1r c3 c1e c2 H g v).mpr hv)⟩

theorem free_gap_disk (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hb : C.model.PureBad) (g : C.model.Gap) (hg : C.model.Free g) :
    ∃ f : Fin C.faceCount, C.face f = C.realize g.atoms ∧
      Nonempty (JordanRegionWitness (C.face f)) := by
  have hface := C.model.free_is_face hb hg
  obtain ⟨f, hf⟩ := C.complement.fullRegionEquiv.surjective ⟨g.atoms, hface⟩
  have hs : C.face f = C.realize g.atoms := by
    have h := C.fullDictionary_realize (C.complement.fullRegionEquiv f)
    rw [C.fullDictionary_face, hf] at h
    exact h
  refine ⟨f, hs, ?_⟩
  rw [hs]
  exact C.gap_jordan_witness c1 c1r c3 c1e c2 H g

theorem good_face_disk (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.model.GoodFace r) :
    Nonempty (JordanRegionWitness (C.realize r)) := by
  obtain ⟨_, g, hg, _, _, _⟩ := hr
  rw [← hg]
  exact C.gap_jordan_witness c1 c1r c3 c1e c2 H g

/-- An actual closed-disk chart, ready to be supplied to the later Cone code. -/
def goodFaceDiskPatch (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.model.GoodFace r) :
    DiskPatch (closure (C.realize r)) :=
  (Classical.choice (C.good_face_disk c1 c1r c3 c1e c2 H hr)).disk

theorem good_face_closure_interior (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.model.GoodFace r) :
    interior (closure (C.realize r)) = C.realize r :=
  (Classical.choice (C.good_face_disk c1 c1r c3 c1e c2 H hr)).interior_eq

theorem good_face_closure_frontier (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.model.GoodFace r) :
    frontier (closure (C.realize r)) = frontier (C.realize r) :=
  (Classical.choice (C.good_face_disk c1 c1r c3 c1e c2 H hr)).frontier_closed

theorem gap_boundary_mark_iff_owner (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) (v : Mark) :
    mark v ∈ frontier (C.realize g.atoms) ↔ v ∈ usedMarks G g.owner.1 := by
  rw [C.gap_boundary_mark_iff c1 c1r c3 c1e c2 H]
  rw [C.model.gap_X (C.object_planarity c1 c1r c3 c1e c2 H), C.model_used]

theorem gap_boundary_marks_set (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (g : C.model.Gap) : frontier (C.realize g.atoms) ∩ marks =
      mark '' (usedMarks G g.owner.1 : Set Mark) := by
  ext x
  constructor
  · rintro ⟨hx, v, rfl⟩
    exact ⟨v, (C.gap_boundary_mark_iff_owner c1 c1r c3 c1e c2 H g v).mp hx, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(C.gap_boundary_mark_iff_owner c1 c1r c3 c1e c2 H g v).mpr hv, v, rfl⟩

theorem free_gap_marks_once (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hb : C.model.PureBad) (g : C.model.Gap) (hg : C.model.Free g) :
    ∃ W : JordanRegionWitness (C.realize g.atoms),
      ∀ v ∈ C.model.X Finset.univ g.atoms, ∃! z : Circle, W.circle z = mark v := by
  rw [C.model.free_X hb hg]
  exact C.gap_boundary_marks_once c1 c1r c3 c1e c2 H g

end Topo.RealRibbon.Certificate

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

theorem spherical_fixed_model_exists (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2 : JordanSchoenflies) (G : ArcSystem E) :
    ∃ C : Certificate G, C.model.Spherical ∧
      ∃ H : C.tamedSystem.OpenEdgeLocalFlatness,
        (∀ Q : Finset E, ∀ r : C.complement.Regions Q,
          (C.dictionaryOfLocalFlatness H Q r).1 = C.realize r.1) ∧
        ∀ g : C.model.Gap, Nonempty (JordanRegionWitness (C.realize g.atoms)) := by
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  have H := c1e E C.tamedSystem hPL
  exact ⟨C, C.spherical c1 c1r c3 c1e c2 H, H,
    C.dictionaryOfLocalFlatness_realize H, C.gap_jordan_witness c1 c1r c3 c1e c2 H⟩

end Topo.RealRibbon
