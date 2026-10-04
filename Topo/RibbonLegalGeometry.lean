import Topo.RibbonLegal

/-! Exact boundary geometry of the fixed-model regions. In particular a
mixed two-loop region has both complete circles as its frontier. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

theorem arc_closed (a : Arc) : IsClosed a.1 := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    simpa only [w.image] using w.isClosedEmbedding.isClosed_range
  · obtain ⟨w⟩ := hc
    simpa only [w.image] using w.isClosedEmbedding.isClosed_range

theorem retainedGraph_closed (G : ArcSystem E) (Q : Finset E) :
    IsClosed (retainedGraph G Q) := by
  rw [retainedGraph_eq_arcs]
  exact isClosed_iUnion_of_finite fun e ↦
    isClosed_iUnion_of_finite fun _ ↦ arc_closed (G.arc e)

end Topo.RealRibbon

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

/-- Boundary incidence gives the whole geometric arc in the closure, not
merely one arbitrarily chosen band-side test point. -/
theorem boundary_arc_closure (hG : G.vertices = usedMarks G Finset.univ)
    (H : G.OpenEdgeLocalFlatness) {Q : Finset E}
    {r : Finset (Budget.Atom E F)} (hr : P.ribbon.IsRegion Q r)
    {e : E} (he : e ∈ P.ribbon.boundary Q r) : (G.arc e).1 ⊆ closure (P.realize r) := by
  have hs : Budget.Atom.face (P.side (e, false)) ∈ r ∨
      Budget.Atom.face (P.side (e, true)) ∈ r := (Finset.mem_filter.mp he).2
  have side (b : Bool) (hb : Budget.Atom.face (P.side (e, b)) ∈ r) :
      (G.arc e).1 ⊆ closure (P.realize r) := by
    obtain ⟨x, hxe, hxf⟩ := P.edge_side_closure (e, b)
    have hface : x ∈ closure (P.face (P.side (e, b))) :=
      closure_mono Set.sdiff_subset hxf
    have ha := P.edge_subset_face_closure_of_local_flatness H hxe hface
    have has : (G.arc e).interior ⊆ closure (P.realize r) :=
      ha.trans (closure_mono (P.face_subset_region hG hr hb))
    have hcl := closure_mono has
    rw [arc_closure_interior, closure_closure] at hcl
    exact hcl
  exact hs.elim (side false) (side true)

end Topo.ClassicalInputs.PlanarComplement

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

theorem realize_open (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) : IsOpen (C.realize r) := by
  let : LocallyConnectedSpace Space :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) Space
  obtain ⟨x, hx⟩ := (C.region_support_connected hr).nonempty
  rw [← C.component_eq_realize_of_local_flatness H Q ⟨r, hr⟩ hx]
  exact (retainedGraph_closed G Q).isOpen_compl.connectedComponentIn

theorem realize_frontier_subset (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) : frontier (C.realize r) ⊆ retainedGraph G Q := by
  intro x hx
  by_contra hxG
  have hD := C.dictionaryOfLocalFlatness_realize H Q ⟨r, hr⟩
  have hxD : x ∈ closure (C.dictionaryOfLocalFlatness H Q ⟨r, hr⟩).1 :=
    hD.symm ▸ hx.1
  have hm := component_closure_inter_source (C.dictionaryOfLocalFlatness H Q ⟨r, hr⟩)
    hxD hxG
  have hxr : x ∈ C.realize r := hD ▸ hm
  exact hx.2 ((C.realize_open H hr).interior_eq.symm ▸ hxr)

theorem boundary_arc_closure (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) {e : E} (he : e ∈ C.model.boundary Q r) :
    (G.arc e).1 ⊆ closure (C.realize r) := by
  have hdec : (fun a b : Fin C.faceCount ↦ Classical.propDecidable (a = b)) =
      instDecidableEqFin C.faceCount := Subsingleton.elim _ _
  have h := C.complement.boundary_arc_closure C.tamed_tight H (Q := Q) (r := r) (e := e)
  rw [hdec] at h
  have h := h hr he
  intro x hx
  have hx' : C.motion.slice 1 x ∈ (C.tamedSystem.arc e).1 := ⟨x, hx, rfl⟩
  have hh := h hx'
  change x ∈ C.motion.slice 1 ⁻¹' closure (C.complement.realize r) at hh
  rw [(C.motion.slice 1).preimage_closure] at hh
  exact hh

theorem pair_region_frontier (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {e f : E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r) (hb : C.model.boundary {e, f} r = {e, f}) :
    frontier (C.realize r) = (G.arc e).1 ∪ (G.arc f).1 := by
  apply Set.Subset.antisymm
  · simpa only [retainedGraph_pair] using C.realize_frontier_subset H hr
  · have he : e ∈ C.model.boundary {e, f} r := by simp [hb]
    have hf : f ∈ C.model.boundary {e, f} r := by simp [hb]
    intro x hx
    refine ⟨hx.elim (fun h ↦ C.boundary_arc_closure H hr he h)
      (fun h ↦ C.boundary_arc_closure H hr hf h), ?_⟩
    intro hxi
    exact C.realize_subset_complement hr (interior_subset hxi)
      (by simpa only [retainedGraph_pair] using hx)

/-- For non-loops the entire closed complementary side really is a disk.
Both its interior and its frontier are identified as sphere subsets. -/
theorem nonloop_pair_disk (c2a : JordanSchoenflies)
    (H : C.tamedSystem.OpenEdgeLocalFlatness) {e f : E} (hef : e ≠ f)
    (he : ¬ C.model.Loop e) (hends : C.model.ends e = C.model.ends f)
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.model.IsRegion {e, f} r) :
    Nonempty (DiskPatch (closure (C.realize r))) ∧
      interior (closure (C.realize r)) = C.realize r ∧
      frontier (closure (C.realize r)) = (G.arc e).1 ∪ (G.arc f).1 := by
  have hn : ¬ (G.arc e).Loop := mt (C.legal_model_loop_iff e).mpr he
  have hends' : (G.arc e).ends = (G.arc f).ends := by simpa using hends
  have hnf : ¬ (G.arc f).Loop := by
    change ¬ (G.arc f).ends.card = 1
    rw [← hends']
    exact hn
  obtain ⟨a⟩ := (G.arc e).nonloop_iff_segment.mp hn
  obtain ⟨b⟩ := (G.arc f).nonloop_iff_segment.mp hnf
  obtain ⟨b, hf, hl⟩ := a.align b hends'
  obtain ⟨j, hj, hJ⟩ := a.union_circle b hf hl (G.disjoint e f hef)
  obtain ⟨J⟩ := c2a j hj
  rw [hJ] at J
  obtain ⟨c, hc⟩ := C.pair_region_eq_side H hr J
  rw [hc]
  exact ⟨⟨J.legal_diskPatch c⟩, J.legal_closedSide_interior c,
    J.legal_closedSide_frontier c⟩

/-- If a region has no interior marks, all marks of its closure lie on the
retained graph. This is also valid for the pinched frontier of two loops. -/
theorem empty_region_closure_marks (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {Q : Finset E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion Q r) (hk : Budget.Map.k r = 0) :
    closure (C.realize r) ∩ marks ⊆ retainedGraph G Q := by
  rintro x ⟨hx, hm⟩
  rw [closure_eq_self_union_frontier] at hx
  rcases hx with hx | hx
  · exact False.elim (Set.disjoint_left.mp (C.realize_no_marks hk) hx hm)
  · exact C.realize_frontier_subset H hr hx

/-- The empty mixed region touches the marking exactly at the COMMON base
point. It is not asserted that this closure is a closed disk. -/
theorem empty_loop_pair_closure_marks (H : C.tamedSystem.OpenEdgeLocalFlatness)
    {e f : E} {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r) (hb : C.model.boundary {e, f} r = {e, f})
    (hk : Budget.Map.k r = 0) (a : CircleWitness (G.arc e).1)
    (hends : C.model.ends e = C.model.ends f) :
    closure (C.realize r) ∩ marks = {mark a.base} := by
  have hend : (G.arc e).ends = {a.base} := a.endpoints
  have hendf : (G.arc f).ends = {a.base} := by
    rw [← C.model_ends, ← hends, C.model_ends, hend]
  apply Set.Subset.antisymm
  · rintro x ⟨hx, ⟨v, rfl⟩⟩
    have hgraph := C.empty_region_closure_marks H hr hk ⟨hx, Set.mem_range_self v⟩
    rw [retainedGraph_pair] at hgraph
    have hv : v ∈ ({a.base} : Finset Mark) := by
      rcases hgraph with he | hf
      · have hv := (mem_endpoints _ _).mpr he
        change v ∈ (G.arc e).ends at hv
        rwa [hend] at hv
      · have hv := (mem_endpoints _ _).mpr hf
        change v ∈ (G.arc f).ends at hv
        rwa [hendf] at hv
    exact congrArg mark (Finset.mem_singleton.mp hv)
  · intro x hx
    have hx' : x = mark a.base := hx
    subst x
    refine ⟨?_, Set.mem_range_self _⟩
    apply frontier_subset_closure
    rw [C.pair_region_frontier H hr hb]
    left
    apply (mem_endpoints _ _).mp
    change a.base ∈ (G.arc e).ends
    simp [hend]

end Topo.RealRibbon.Certificate

namespace Topo.MarkedSphere
open RealRibbon ClassicalInputs

/-- A union of two disjoint nonempty open edges cannot itself be one arc.
In the same-basepoint-loop case this prevents a false application of C2a to
the mixed region frontier as though it were an embedded circle. -/
theorem union_not_arc {a b : Arc} (hd : Disjoint a.interior b.interior) :
    ¬ IsArc (a.1 ∪ b.1) := by
  intro hab
  let c : Arc := ⟨a.1 ∪ b.1, hab⟩
  have hc := (arc_interior_connected c).isPreconnected
  have hcover : c.interior ⊆ a.1ᶜ ∪ b.1ᶜ := by
    intro x hx
    by_cases ha : x ∈ a.1
    · right
      intro hb
      exact Set.disjoint_left.mp hd ⟨ha, hx.2⟩ ⟨hb, hx.2⟩
    · exact Or.inl ha
  obtain ⟨x, hx⟩ := (arc_interior_connected a).nonempty
  obtain ⟨y, hy⟩ := (arc_interior_connected b).nonempty
  have hxb : x ∉ b.1 := by
    intro h
    exact Set.disjoint_left.mp hd hx ⟨h, hx.2⟩
  have hya : y ∉ a.1 := by
    intro h
    exact Set.disjoint_left.mp hd ⟨h, hy.2⟩ hy
  obtain ⟨z, hz, hza, hzb⟩ := hc a.1ᶜ b.1ᶜ (arc_closed a).isOpen_compl
    (arc_closed b).isOpen_compl hcover
    ⟨y, ⟨Or.inr hy.1, hy.2⟩, hya⟩ ⟨x, ⟨Or.inl hx.1, hx.2⟩, hxb⟩
  exact hz.1.elim hza hzb

/-- Even an UNMARKED circle parametrization cannot parametrize two loops
meeting only at their common base point. This is a genuine pinched frontier. -/
theorem loop_union_not_jordan {a b : Arc} (ha : a.Loop)
    (hd : Disjoint a.interior b.interior) (he : a.ends = b.ends) :
    ¬ ∃ f : C(Circle, Space), Function.Injective f ∧ Set.range f = a.1 ∪ b.1 := by
  rintro ⟨f, hf, hr⟩
  obtain ⟨w⟩ := a.loop_iff_circle.mp ha
  have hbase : mark w.base ∈ a.1 := w.image.subset ⟨1, w.based⟩
  obtain ⟨z0, hz0⟩ := hr.symm ▸ (show mark w.base ∈ a.1 ∪ b.1 from Or.inl hbase)
  have base_only {x : Space} (hx : x ∈ a.1 ∪ b.1) (hm : x ∈ marks) : x = mark w.base := by
    obtain ⟨v, rfl⟩ := hm
    have hv : v ∈ a.ends := by
      rcases hx with hx | hx
      · exact (mem_endpoints _ _).mpr hx
      · rw [he]
        exact (mem_endpoints _ _).mpr hx
    have hends : a.ends = {w.base} := w.endpoints
    rw [hends] at hv
    exact congrArg mark (Finset.mem_singleton.mp hv)
  have W : CircleWitness (a.1 ∪ b.1) := {
    base := w.base
    param := fun z ↦ f (z0 * z)
    continuous := f.continuous.comp (continuous_const.mul continuous_id)
    injective := hf.comp (fun _ _ h ↦ mul_left_cancel h)
    image := by
      change Set.range (f ∘ (fun z : Circle ↦ z0 * z)) = _
      have hs : Function.Surjective (fun z : Circle ↦ z0 * z) :=
        fun z ↦ ⟨z0⁻¹ * z, by simp⟩
      rw [Set.range_comp, hs.range_eq, Set.image_univ, hr]
    based := by simpa using hz0
    avoids := by
      intro z hz hm
      have hmem : f (z0 * z) ∈ a.1 ∪ b.1 := hr.subset (Set.mem_range_self _)
      have hb := base_only hmem hm
      have hz' : z0 * z = z0 * 1 := hf (by simpa using hb.trans hz0.symm)
      exact hz (mul_left_cancel hz') }
  exact union_not_arc hd (Or.inr ⟨W⟩)

end Topo.MarkedSphere
