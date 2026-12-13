import Topo.RibbonVertexAttribution

/-! The general-Q SphereRibbonBridge dictionary, conditional only on named local geometric
obligations. No obligation below is asserted without its proof argument. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

/-- The last local openness assertion, expressed as a proof parameter.
All atom connectivity, adjacency, and restored-vertex facts are proved. -/
structure ComponentLocalObligations : Prop where
  edge_neighborhood : ∀ (Q : Finset E) (r : Finset (Budget.Atom E F)),
    P.ribbon.IsRegion Q r → ∀ e, e ∉ Q → Budget.Atom.edge e ∈ r →
    ∀ x ∈ (G.arc e).interior, ∃ U : Set Space,
      IsOpen U ∧ x ∈ U ∧ U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r

theorem atoms_connected (a : Budget.Atom E F) :
    IsConnected (P.atomCarrier a) := by
  cases a with
  | mark v => exact isConnected_singleton
  | edge e => exact arc_interior_connected (G.arc e)
  | face f => exact P.face_atom_connected f

theorem adjacent_atoms_connected (hG : G.vertices = usedMarks G Finset.univ)
    {a b : Budget.Atom E F} (hab : P.ribbon.adj a b) :
    IsConnected (P.atomCarrier a ∪ P.atomCarrier b) := by
  have directed {a b : Budget.Atom E F} (hab : P.ribbon.directed a b) :
      IsConnected (P.atomCarrier a ∪ P.atomCarrier b) := by
    cases a <;> cases b <;> try exact False.elim hab
    · exact P.mark_edge_connected hab
    · exact P.unused_mark_face_connected hG P.face_atom_connected hab.1 hab.2
    · rename_i e f
      change P.side (e, false) = f ∨ P.side (e, true) = f at hab
      rcases hab with hab | hab
      · simpa only [hab] using P.edge_face_connected P.face_atom_connected (e, false)
      · simpa only [hab] using P.edge_face_connected P.face_atom_connected (e, true)
  rcases hab with hab | hab
  · exact directed hab
  · simpa only [Set.union_comm] using directed hab

/-- Openness is checked separately at faces, globally unused marks,
restored used vertices, and restored edge interiors. -/
theorem region_neighborhood (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) {Q : Finset E}
    {r : Finset (Budget.Atom E F)} (hr : P.ribbon.IsRegion Q r)
    {x : Space} (hx : x ∈ P.realize r) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r := by
  obtain ⟨a, ha, hxa⟩ := FinitePartition.mem_support.mp hx
  cases a with
  | edge e =>
      exact L.edge_neighborhood Q r hr e
        ((P.ribbon.mem_active_edge Q e).mp (hr.2.1 ha)) ha x hxa
  | face f =>
      exact ⟨P.face f, P.open_face f, hxa.1,
        fun _ hy ↦ P.face_subset_region hG hr ha hy.1⟩
  | mark v =>
      have he : x = mark v := hxa
      subst x
      have hv : v ∉ usedMarks G Q := by
        simpa only [ribbon_used] using
          (P.ribbon.mem_active_mark Q v).mp (hr.2.1 ha)
      by_cases hvG : v ∈ G.vertices
      · let w : G.Vertex := ⟨v, hvG⟩
        have hm : mark v ∈ interior (Set.range (N.vertexDisk w)) := by
          rw [← N.vertex_inside w]
          exact ⟨discCenter, by simp [discInside, discCenter], N.vertex_center w⟩
        exact ⟨interior (Set.range (N.vertexDisk w)), isOpen_interior, hm,
          fun _ hy ↦ P.restored_vertex_disk_in_region hG Q r hr w hv ha
            (interior_subset hy.1)⟩
      · have hfull : v ∉ P.ribbon.used Finset.univ := by
          rwa [ribbon_used, ← hG]
        have hface : Budget.Atom.face (P.ribbon.unusedFace v) ∈ r :=
          hr.2.2 _ ha _ (P.ribbon.mem_active_face Q _)
            (Or.inl ⟨hfull, rfl⟩)
        have hm : mark v ∈ P.face (P.ribbon.unusedFace v) := P.unusedFace_spec hvG
        exact ⟨P.face (P.ribbon.unusedFace v), P.open_face _, hm,
          fun _ hy ↦ P.face_subset_region hG hr hface hy.1⟩

theorem region_relatively_open (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) (Q : Finset E)
    (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r) :
    IsOpen ((Subtype.val : ↥((retainedGraph G Q)ᶜ) → Space) ⁻¹' P.realize r) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, hU, hxU, hsub⟩ := P.region_neighborhood hG L hr hx
  exact ⟨Subtype.val ⁻¹' U, fun y hy ↦ hsub ⟨hy, y.2⟩,
    hU.preimage continuous_subtype_val, hxU⟩

def componentPartition (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) (Q : Finset E) :
    FinitePartition.ComponentPartition (retainedGraph G Q)ᶜ
      (P.ribbon.active Q) P.ribbon.adj P.atomCarrier where
  symmetric := P.ribbon.adj_symm
  cover := P.active_carriers_cover hG Q
  disjoint := fun a _ b _ h ↦ P.atomCarrier_disjoint h
  connected := fun a _ ↦ P.atoms_connected a
  adjacent := fun _ _ _ _ h ↦ (P.adjacent_atoms_connected hG h).isPreconnected
  open_support := P.region_relatively_open hG L Q

/-- Connectedness of every realized RibbonBudget region is now unconditional; only
its maximality still uses the restored-edge neighborhood obligation. -/
theorem region_support_connected (hG : G.vertices = usedMarks G Finset.univ)
    {Q : Finset E} {r : Finset (Budget.Atom E F)} (hr : P.ribbon.IsRegion Q r) :
    IsConnected (P.realize r) :=
  FinitePartition.support_connected hr.1 (fun a _ ↦ P.atoms_connected a)
    (fun _ _ _ _ h ↦ (P.adjacent_atoms_connected hG h).isPreconnected)

def dictionaryOfLocal (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) (Q : Finset E) :
    P.Regions Q ≃ Components (retainedGraph G Q)ᶜ :=
  (P.componentPartition hG L Q).dictionary

@[simp] theorem dictionaryOfLocal_realize
    (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) (Q : Finset E) (r : P.Regions Q) :
    (P.dictionaryOfLocal hG L Q r).1 = P.realize r.1 := rfl

theorem region_component_eq (hG : G.vertices = usedMarks G Finset.univ)
    (L : P.ComponentLocalObligations) (Q : Finset E) (r : P.Regions Q)
    {x : Space} (hx : x ∈ P.realize r.1) :
    connectedComponentIn (retainedGraph G Q)ᶜ x = P.realize r.1 :=
  (P.componentPartition hG L Q).component_eq r hx

end Topo.ClassicalInputs.PlanarComplement
