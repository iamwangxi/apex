import Topo.RibbonDiskDictionary
import Topo.RibbonFaceCount

/-! Geometric boundary recovery for the fixed ribbon model. No object,
freeness, Jordan boundary, or degree assumption enters these lemmas. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

theorem transverse_axis_in_face_closure (e : E) (f : F) (s : unitInterval)
    (hs : s = 0 ∨ s = 1) (hf : N.band e (mid, s) ∈ P.face f) :
    N.band e (mid, mid) ∈ closure (P.face f) := by
  let g : unitInterval → Space := fun q ↦ N.band e (mid, q)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_const.prodMk continuous_id)
  have ht : (0 : unitInterval) < mid ∧ mid < 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have lower : g '' Set.Ico 0 mid ⊆ G.graphᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h
    exact (ne_of_lt hq.2) ((N.band_graph_iff e mid q).mp h)
  have upper : g '' Set.Ioc mid 1 ⊆ G.graphᶜ := by
    rintro _ ⟨q, hq, rfl⟩ h
    exact (ne_of_gt hq.1) ((N.band_graph_iff e mid q).mp h)
  rcases hs with rfl | rfl
  · have hsub : g '' Set.Ico 0 mid ⊆ P.face f := by
      have h := (isPreconnected_Ico.image g hg.continuousOn).subset_connectedComponentIn
        (show g 0 ∈ g '' Set.Ico 0 mid from ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩) lower
      rwa [P.component f hf] at h
    apply closure_mono hsub
    apply hg.continuousOn.image_closure
    refine ⟨mid, ?_, rfl⟩
    rw [closure_Ico ht.1.ne]
    exact ⟨ht.1.le, le_rfl⟩
  · have hsub : g '' Set.Ioc mid 1 ⊆ P.face f := by
      have h := (isPreconnected_Ioc.image g hg.continuousOn).subset_connectedComponentIn
        (show g 1 ∈ g '' Set.Ioc mid 1 from ⟨1, ⟨ht.2, le_rfl⟩, rfl⟩) upper
      rwa [P.component f hf] at h
    apply closure_mono hsub
    apply hg.continuousOn.image_closure
    refine ⟨mid, ?_, rfl⟩
    rw [closure_Ioc ht.2.ne]
    exact ⟨le_rfl, ht.2.le⟩

theorem side_arc_subset_closure (H : G.OpenEdgeLocalFlatness) (e : E) (b : Bool) :
    (G.arc e).1 ⊆ closure (P.face (P.side (e, b))) := by
  have hmid : unitInterval.symm mid = mid := by
    apply Subtype.ext
    norm_num [mid, unitInterval.symm]
  have hm : N.band e (mid, mid) ∈ closure (P.face (P.side (e, b))) := by
    have hf := P.sideCurve_mem_face (e, b) mid
    cases b <;> cases h : P.sideChoice e
      <;> simp only [sideCurve, h, Bool.false_eq_true, ↓reduceIte, hmid] at hf
    all_goals exact P.transverse_axis_in_face_closure e _ _ (by simp) hf
  have hsub := P.edge_subset_face_closure_of_local_flatness H (N.midpoint_mem_edge e) hm
  have hcl := closure_mono hsub
  rwa [arc_closure_interior, isClosed_closure.closure_eq] at hcl

theorem boundary_arc_subset_closure (hG : G.vertices = usedMarks G Finset.univ)
    (H : G.OpenEdgeLocalFlatness) {Q : Finset E} {r : Finset (Budget.Atom E F)}
    (hr : P.ribbon.IsRegion Q r) {e : E} (he : e ∈ P.ribbon.boundary Q r) :
    (G.arc e).1 ⊆ closure (P.realize r) := by
  rcases (Finset.mem_filter.mp he).2 with hf | hf
  · exact (P.side_arc_subset_closure H e false).trans
      (closure_mono (P.face_subset_region hG hr hf))
  · exact (P.side_arc_subset_closure H e true).trans
      (closure_mono (P.face_subset_region hG hr hf))

theorem edge_closure_region_iff (hG : G.vertices = usedMarks G Finset.univ)
    (H : G.OpenEdgeLocalFlatness) {Q : Finset E} {r : Finset (Budget.Atom E F)}
    (hr : P.ribbon.IsRegion Q r) {e : E} (he : e ∈ Q)
    {x : Space} (hx : x ∈ (G.arc e).interior) :
    x ∈ closure (P.realize r) ↔ e ∈ P.ribbon.boundary Q r := by
  constructor
  · intro hxr
    have hcl : closure (P.realize r) = ⋃ a ∈ (r : Set (Budget.Atom E F)),
        closure (P.atomCarrier a) := by
      exact r.closure_biUnion P.atomCarrier
    rw [hcl] at hxr
    obtain ⟨a, ha, hxa⟩ := FinitePartition.mem_support.mp hxr
    apply Finset.mem_filter.mpr
    refine ⟨he, ?_⟩
    cases a with
    | mark v =>
        have h : x = mark v := by
          change x ∈ closure ({mark v} : Set Space) at hxa
          simpa only [isClosed_singleton.closure_eq, Set.mem_singleton_iff] using hxa
        exact False.elim (hx.2 ⟨v, h.symm⟩)
    | edge j =>
        change x ∈ closure (G.arc j).interior at hxa
        rw [arc_closure_interior] at hxa
        have hej : e = j := by
          by_contra hn
          exact Set.disjoint_left.mp (G.disjoint e j hn) hx ⟨hxa, hx.2⟩
        exact False.elim (((P.ribbon.mem_active_edge Q j).mp (hr.2.1 ha)) (hej ▸ he))
    | face f =>
        have hxf := closure_mono (Set.diff_subset : P.face f \ marks ⊆ P.face f) hxa
        rcases P.edgeFaceIncidence_of_local_flatness H e f x hx hxf with h | h
        · exact Or.inl (by simpa only [ribbon, h] using ha)
        · exact Or.inr (by simpa only [ribbon, h] using ha)
  · intro hb
    exact P.boundary_arc_subset_closure hG H hr hb hx.1

end Topo.ClassicalInputs.PlanarComplement

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

def faceEdges (f : F) : Finset E :=
  Finset.univ.filter fun e ↦ P.side (e, false) = f ∨ P.side (e, true) = f

@[simp] theorem mem_faceEdges (f : F) (e : E) :
    e ∈ P.faceEdges f ↔ P.side (e, false) = f ∨ P.side (e, true) = f := by
  simp [faceEdges]

theorem face_frontier_subset_graph (f : F) : frontier (P.face f) ⊆ G.graph := by
  intro x hx
  by_contra h
  obtain ⟨g, hg⟩ := P.face_exists h
  have hfg := P.face_of_closure hx.1 hg
  subst g
  exact hx.2 ((P.open_face f).interior_eq.symm ▸ hg)

theorem face_frontier_eq_edges (hG : G.vertices = usedMarks G Finset.univ)
    (H : G.OpenEdgeLocalFlatness) (f : F) :
    frontier (P.face f) = ⋃ e ∈ (P.faceEdges f : Set E), (G.arc e).1 := by
  apply Set.Subset.antisymm
  · intro x hx
    have hxG := P.face_frontier_subset_graph f hx
    by_cases hm : x ∈ marks
    · obtain ⟨v, rfl⟩ := hm
      have hv := (mark_mem_graph G v).mp hxG
      have hc : mark v ∈ interior (Set.range (N.vertexDisk ⟨v, hv⟩)) := by
        rw [← N.vertex_inside]
        exact ⟨discCenter, by simp [discInside, discCenter], N.vertex_center _⟩
      obtain ⟨y, hyd, hyf⟩ := mem_closure_iff.mp hx.1 _ isOpen_interior hc
      obtain ⟨e, he, hside⟩ := P.vertex_face_incident hG ⟨v, hv⟩ f
        ⟨y, hyf, interior_subset hyd⟩
      exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr
        ⟨(P.mem_faceEdges f e).mpr hside,
          (mem_endpoints _ _).mp (by simpa only [ribbon_ends, Arc.ends] using he)⟩⟩
    · rcases hxG with hxG | ⟨v, _, hv⟩
      · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hxG
        have hs := P.edgeFaceIncidence_of_local_flatness H e f x ⟨he, hm⟩ hx.1
        exact Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨(P.mem_faceEdges f e).mpr hs, he⟩⟩
      · exact False.elim (hm ⟨v, hv⟩)
  · rintro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have hc : x ∈ closure (P.face f) := by
      rcases (P.mem_faceEdges f e).mp he with hs | hs
      · simpa only [hs] using P.side_arc_subset_closure H e false hxe
      · simpa only [hs] using P.side_arc_subset_closure H e true hxe
    exact ⟨hc, fun hi ↦ P.face_subset f (interior_subset hi)
      (Or.inl (Set.mem_iUnion.mpr ⟨e, hxe⟩))⟩

theorem faceEdges_eq_boundary (f : F) :
    P.faceEdges f = P.ribbon.boundary Finset.univ (P.ribbon.faceAtoms f) := by
  ext e
  simp only [mem_faceEdges, Budget.Map.boundary, Finset.mem_filter,
    Finset.mem_univ, true_and, Budget.Map.face_mem_faceAtoms]
  rfl

end Topo.ClassicalInputs.PlanarComplement

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

theorem edge_closure_realize_iff (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) {e : E} (he : e ∈ Q)
    {x : Space} (hx : x ∈ (G.arc e).interior) :
    x ∈ closure (C.realize r) ↔ e ∈ C.model.boundary Q r := by
  have hx' : C.motion.slice 1 x ∈ (C.tamedSystem.arc e).interior := by
    change C.motion.slice 1 x ∈ ((G.arc e).map (isotopySlice C.motion 1)).interior
    rw [← (G.arc e).map_interior (isotopySlice C.motion 1)]
    exact ⟨x, hx, rfl⟩
  have hcl : closure (C.realize r) =
      C.motion.slice 1 ⁻¹' closure (C.complement.realize r) :=
    (C.motion.slice 1).preimage_closure _ |>.symm
  rw [hcl]
  have hdec : (fun a b : Fin C.faceCount ↦ Classical.propDecidable (a = b)) =
      instDecidableEqFin C.faceCount := Subsingleton.elim _ _
  have hs := C.complement.edge_closure_region_iff C.tamed_tight H hr he hx'
  rw [hdec] at hs
  exact hs

end Topo.RealRibbon.Certificate
