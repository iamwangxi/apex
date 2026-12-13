import Topo.RealRibbon

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon

/-- A finite closed cover of a connected space cannot split into two groups
whose carriers are disjoint. Intersections may be joined by several atom steps. -/
theorem connected_of_closed_cover {X A : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [Nonempty X] [Fintype A] [DecidableEq A]
    (adj : A → A → Prop) (hs : Symmetric adj) (C : A → Set X)
    (hc : ∀ a, IsClosed (C a)) (hn : ∀ a, (C a).Nonempty)
    (hcover : (⋃ a, C a) = Set.univ)
    (hi : ∀ a b, (C a ∩ C b).Nonempty →
      Relation.ReflTransGen (Budget.Step adj Finset.univ) a b) :
    Budget.Connected adj Finset.univ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : x ∈ ⋃ a, C a := hcover.symm ▸ Set.mem_univ x
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨r, hr, har⟩ := Budget.exists_region adj hs Finset.univ (Finset.mem_univ a)
  let U : Set X := ⋃ i ∈ (r : Set A), C i
  let V : Set X := ⋃ i ∈ ((Finset.univ \ r : Finset A) : Set A), C i
  have hU : IsClosed U := isClosed_biUnion_finset (fun i _ ↦ hc i)
  have hV : IsClosed V := isClosed_biUnion_finset (fun i _ ↦ hc i)
  have hd : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨i, hiU⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hir, hyi⟩ := Set.mem_iUnion.mp hiU
    obtain ⟨j, hjV⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hjr, hyj⟩ := Set.mem_iUnion.mp hjV
    exact (Finset.mem_sdiff.mp hjr).2
      (Budget.walk_mem hr hir (hi i j ⟨y, hyi, hyj⟩))
  have hu : U ∪ V = Set.univ := by
    rw [← hcover]
    ext y
    simp only [U, V, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, _, h⟩ | ⟨i, _, h⟩) <;> exact ⟨i, h⟩
    · rintro ⟨i, h⟩
      by_cases hir : i ∈ r
      · exact Or.inl ⟨i, hir, h⟩
      · exact Or.inr ⟨i, hir, h⟩
  have hVc : Uᶜ = V := by
    ext y
    have hmem : y ∈ U ∪ V := hu.symm ▸ Set.mem_univ y
    have hc' : y ∈ U ∨ y ∈ V := hmem
    have hd' : y ∈ U → y ∈ V → False := fun h1 h2 ↦ Set.disjoint_left.mp hd h1 h2
    constructor
    · intro hy; exact hc'.resolve_left hy
    · intro hy hu; exact hd' hu hy
  have hUo : IsOpen U := isClosed_compl_iff.mp (hVc ▸ hV)
  have hUn : U.Nonempty := ⟨x, Set.mem_iUnion.mpr ⟨a,
    Set.mem_iUnion.mpr ⟨har, ha⟩⟩⟩
  have hUU : U = Set.univ := (show IsClopen U from ⟨hU, hUo⟩).eq_univ hUn
  have hrU : r = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    obtain ⟨y, hy⟩ := hn b
    have hyU : y ∈ U := hUU.symm ▸ Set.mem_univ y
    obtain ⟨i, hiU⟩ := Set.mem_iUnion.mp hyU
    obtain ⟨hir, hyi⟩ := Set.mem_iUnion.mp hiU
    exact Budget.walk_mem hr hir (hi i b ⟨y, hyi, hy⟩)
  exact hrU ▸ hr.1

end Topo.RealRibbon

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon Budget
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

abbrev Reach (a b : Atom E F) :=
  Relation.ReflTransGen (Budget.Step P.ribbon.adj Finset.univ) a b

theorem reach_adj {a b : Atom E F} (h : P.ribbon.adj a b) : P.Reach a b :=
  Relation.ReflTransGen.single ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩

theorem reach_symm {a b : Atom E F} (h : P.Reach a b) : P.Reach b a := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head ⟨h.2.1, h.1, P.ribbon.adj_symm h.2.2⟩

theorem origin_mem_ends (d : E × Bool) : P.ribbon.origin d ∈ P.ribbon.ends d.1 := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [Budget.Map.origin, Budget.Map.ends]

theorem vertex_band_ends (e : E) (v : G.Vertex) {x : Space}
    (he : x ∈ Set.range (N.band e)) (hv : x ∈ Set.range (N.vertexDisk v)) :
    v.1 ∈ P.ribbon.ends e := by
  have hi : x ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) := ⟨he, hv⟩
  have ht : N.tail e = v ∨ N.head e = v := by
    by_contra hn
    rw [N.attach e v] at hi
    simp [(not_or.mp hn).1, (not_or.mp hn).2] at hi
  rcases ht with ht | ht
  · exact Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val ht).symm)
  · exact Finset.mem_insert.mpr (Or.inr
      (Finset.mem_singleton.mpr (congrArg Subtype.val ht).symm))

include P in
theorem sideCurve_on_band (d : E × Bool) :
    Set.range (sideCurve N P.sideChoice d) ⊆ Set.range (N.band d.1) := by
  rintro x ⟨t, rfl⟩
  rcases d with ⟨e, b⟩
  cases b
  · exact ⟨(t, if P.sideChoice e then 1 else 0), rfl⟩
  · exact ⟨(unitInterval.symm t, if P.sideChoice e then 0 else 1), rfl⟩

theorem boundary_dart (hG : G.vertices = usedMarks G Finset.univ)
    (f : F) {x : Space} (hp : x ∈ P.piece f) (hn : x ∈ N.carrier) :
    ∃ d : E × Bool, P.side d = f ∧
      (x ∈ Set.range (sideCurve N P.sideChoice d) ∨ x ∈ Set.range (P.sector d)) := by
  have hni : x ∉ interior (P.piece f) := by
    intro hi
    have hi' : x ∈ ⋃ g, interior (P.piece g) := Set.mem_iUnion.mpr ⟨f, hi⟩
    rw [P.interiors_cover] at hi'
    exact hi' hn
  have hf : x ∈ frontier (P.piece f) :=
    ⟨(P.piece_closed f).closure_eq.symm ▸ hp, hni⟩
  rw [P.piece_boundary] at hf
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hf
  rw [P.walk_range ⟨f, i⟩ (P.walk_nonempty hG ⟨f, i⟩)] at hi
  obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hi
  obtain ⟨hdw, hdx⟩ := Set.mem_iUnion.mp hd
  exact ⟨d, P.side_of_mem_walk hdw, hdx⟩

include P in
theorem vertex_subset_carrier (v : G.Vertex) :
    Set.range (N.vertexDisk v) ⊆ N.carrier := by
  rw [N.union]
  intro x hx
  exact Or.inl (Set.mem_iUnion.mpr ⟨v, hx⟩)

include P in
theorem band_subset_carrier (e : E) : Set.range (N.band e) ⊆ N.carrier := by
  rw [N.union]
  intro x hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨e, hx⟩)

theorem reach_mark_edge {v : MarkedSphere.Mark} {e : E} (h : v ∈ P.ribbon.ends e) :
    P.Reach (.mark v) (.edge e) := P.reach_adj (Or.inl h)

theorem reach_edge_face (d : E × Bool) (f : F) (h : P.side d = f) :
    P.Reach (.edge d.1) (.face f) := by
  apply P.reach_adj
  apply Or.inl
  rcases d with ⟨e, b⟩
  cases b
  · exact Or.inl h
  · exact Or.inr h

theorem vertex_piece_reach (hG : G.vertices = usedMarks G Finset.univ)
    (v : G.Vertex) (f : F) {x : Space}
    (hv : x ∈ Set.range (N.vertexDisk v)) (hp : x ∈ P.piece f) :
    P.Reach (.mark v.1) (.face f) := by
  obtain ⟨d, hdf, hd | hd⟩ := P.boundary_dart hG f hp (P.vertex_subset_carrier v hv)
  · have he := P.vertex_band_ends d.1 v (P.sideCurve_on_band d hd) hv
    exact (P.reach_mark_edge he).trans (P.reach_edge_face d f hdf)
  · have hdv : x ∈ Set.range (N.vertexDisk (origin N (ClassicalInputs.flip d))) := by
      have hc := frontier_subset_closure (P.sector_vertex d hd)
      rwa [(N.vertex_embedding _).isClosed_range.closure_eq] at hc
    have heq : origin N (ClassicalInputs.flip d) = v := by
      by_contra hn
      exact Set.disjoint_left.mp (N.vertex_disjoint _ _ hn) hdv hv
    have he : v.1 ∈ P.ribbon.ends d.1 := by
      rw [← heq]
      simpa only [ribbon_origin, ClassicalInputs.flip] using
        P.origin_mem_ends (ClassicalInputs.flip d)
    exact (P.reach_mark_edge he).trans (P.reach_edge_face d f hdf)

theorem band_piece_reach (hG : G.vertices = usedMarks G Finset.univ)
    (e : E) (f : F) {x : Space}
    (he : x ∈ Set.range (N.band e)) (hp : x ∈ P.piece f) :
    P.Reach (.edge e) (.face f) := by
  obtain ⟨d, hdf, hd | hd⟩ := P.boundary_dart hG f hp (P.band_subset_carrier e he)
  · have heq : d.1 = e := by
      by_contra hn
      exact Set.disjoint_left.mp (N.band_disjoint _ _ hn) (P.sideCurve_on_band d hd) he
    apply P.reach_adj
    apply Or.inl
    rcases d with ⟨j, b⟩
    dsimp at heq
    subst j
    cases b
    · exact Or.inl hdf
    · exact Or.inr hdf
  · let v := origin N (ClassicalInputs.flip d)
    have hdv : x ∈ Set.range (N.vertexDisk v) := by
      have hc := frontier_subset_closure (P.sector_vertex d hd)
      rwa [(N.vertex_embedding v).isClosed_range.closure_eq] at hc
    have hve := P.vertex_band_ends e v he hdv
    exact (P.reach_symm (P.reach_mark_edge hve)).trans
      (P.vertex_piece_reach hG v f hdv hp)

def closedCarrier : Atom E F → Set Space
  | .mark v => if h : v ∈ G.vertices then Set.range (N.vertexDisk ⟨v, h⟩) else {mark v}
  | .edge e => Set.range (N.band e)
  | .face f => P.piece f

theorem closedCarrier_closed (a : Atom E F) : IsClosed (P.closedCarrier a) := by
  cases a with
  | mark v =>
      by_cases h : v ∈ G.vertices
      · exact (by simpa only [closedCarrier, dif_pos h] using
          (N.vertex_embedding ⟨v, h⟩).isClosed_range)
      · simpa only [closedCarrier, dif_neg h] using isClosed_singleton (x := mark v)
  | edge e => exact (N.band_embedding e).isClosed_range
  | face f => exact P.piece_closed f

theorem closedCarrier_nonempty (a : Atom E F) : (P.closedCarrier a).Nonempty := by
  cases a with
  | mark v =>
      by_cases h : v ∈ G.vertices
      · simp only [closedCarrier, dif_pos h]
        exact ⟨_, ⟨discCenter, rfl⟩⟩
      · simp [closedCarrier, h]
  | edge e => exact ⟨_, ⟨(0, 0), rfl⟩⟩
  | face f => exact (P.piece_interior f).nonempty.mono interior_subset

theorem closedCarrier_cover : (⋃ a, P.closedCarrier a) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  by_cases hn : x ∈ N.carrier
  · rw [N.union] at hn
    rcases hn with hv | he
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hv
      apply Set.mem_iUnion.mpr
      refine ⟨.mark v.1, ?_⟩
      simpa only [closedCarrier, dif_pos v.2] using hv
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨.edge e, he⟩
  · have hp : x ∈ (interior N.carrier)ᶜ := fun hi ↦ hn (interior_subset hi)
    rw [← P.pieces_cover] at hp
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hp
    exact Set.mem_iUnion.mpr ⟨.face f, hf⟩

include P in
theorem unused_mark_not_carrier {v : MarkedSphere.Mark} (hv : v ∉ G.vertices) :
    mark v ∉ N.carrier := by
  intro hn
  have h : mark v ∈ N.carrier ∩ marks := ⟨hn, ⟨v, rfl⟩⟩
  rw [N.marks_exact] at h
  obtain ⟨w, hw, he⟩ := h
  exact hv (mark_injective he ▸ hw)

theorem piece_mem_face {f : F} {x : Space} (hp : x ∈ P.piece f)
    (hx : x ∈ G.graphᶜ) : x ∈ P.face f := by
  obtain ⟨g, hg⟩ := P.face_exists hx
  exact (P.face_of_closure (P.piece_closure_face f hp) hg).symm ▸ hg

theorem closedCarrier_mark_reach (hG : G.vertices = usedMarks G Finset.univ)
    (v : MarkedSphere.Mark) (a : Atom E F) {x : Space}
    (hv : x ∈ P.closedCarrier (.mark v)) (ha : x ∈ P.closedCarrier a) :
    P.Reach (.mark v) a := by
  by_cases hvG : v ∈ G.vertices
  · have hv' : x ∈ Set.range (N.vertexDisk ⟨v, hvG⟩) := by
      simpa only [closedCarrier, dif_pos hvG] using hv
    cases a with
    | mark w =>
        by_cases hwG : w ∈ G.vertices
        · have hw' : x ∈ Set.range (N.vertexDisk ⟨w, hwG⟩) := by
            simpa only [closedCarrier, dif_pos hwG] using ha
          have h : v = w := by
            by_contra hn
            exact Set.disjoint_left.mp
              (N.vertex_disjoint _ _ (fun h ↦ hn (congrArg Subtype.val h))) hv' hw'
          subst w
          exact .refl
        · have h : x = mark w := by simpa only [closedCarrier, dif_neg hwG,
            Set.mem_singleton_iff] using ha
          subst x
          exact False.elim (P.unused_mark_not_carrier hwG
            (P.vertex_subset_carrier _ hv'))
    | edge e =>
        exact P.reach_mark_edge (P.vertex_band_ends e ⟨v, hvG⟩ ha hv')
    | face f => exact P.vertex_piece_reach hG ⟨v, hvG⟩ f hv' ha
  · have hx : x = mark v := by simpa only [closedCarrier, dif_neg hvG,
      Set.mem_singleton_iff] using hv
    subst x
    cases a with
    | mark w =>
        by_cases hwG : w ∈ G.vertices
        · have hw' : mark v ∈ Set.range (N.vertexDisk ⟨w, hwG⟩) := by
            simpa only [closedCarrier, dif_pos hwG] using ha
          exact False.elim (P.unused_mark_not_carrier hvG (P.vertex_subset_carrier _ hw'))
        · have h : mark v = mark w := by simpa only [closedCarrier, dif_neg hwG,
            Set.mem_singleton_iff] using ha
          rw [mark_injective h]
    | edge e =>
        exact False.elim (P.unused_mark_not_carrier hvG (P.band_subset_carrier e ha))
    | face f =>
        have hvu : v ∉ P.ribbon.used Finset.univ := by rwa [ribbon_used, ← hG]
        have hf : mark v ∈ P.face f := P.piece_mem_face ha
          (fun h ↦ hvG ((mark_mem_graph G v).mp h))
        exact P.reach_adj (Or.inl ⟨hvu, (P.ribbon_unusedFace hG v hvu f).mpr hf⟩)

theorem closedCarrier_inter_reach (hG : G.vertices = usedMarks G Finset.univ)
    (a b : Atom E F) (h : (P.closedCarrier a ∩ P.closedCarrier b).Nonempty) :
    P.Reach a b := by
  obtain ⟨x, ha, hb⟩ := h
  cases a with
  | mark v => exact P.closedCarrier_mark_reach hG v b ha hb
  | edge e =>
      cases b with
      | mark v => exact P.reach_symm (P.closedCarrier_mark_reach hG v (.edge e) hb ha)
      | edge j =>
          have he : e = j := by
            by_contra hn
            exact Set.disjoint_left.mp (N.band_disjoint _ _ hn) ha hb
          subst j
          exact .refl
      | face f => exact P.band_piece_reach hG e f ha hb
  | face f =>
      cases b with
      | mark v => exact P.reach_symm (P.closedCarrier_mark_reach hG v (.face f) hb ha)
      | edge e => exact P.reach_symm (P.band_piece_reach hG e f hb ha)
      | face g =>
          have he : f = g := by
            by_contra hn
            exact Set.disjoint_left.mp (P.pieces_disjoint _ _ hn) ha hb
          subst g
          exact .refl

theorem ribbon_connected (hG : G.vertices = usedMarks G Finset.univ) :
    Budget.Connected P.ribbon.adj Finset.univ := by
  letI := sphere_connected
  exact connected_of_closed_cover P.ribbon.adj P.ribbon.adj_symm P.closedCarrier
    P.closedCarrier_closed P.closedCarrier_nonempty P.closedCarrier_cover
    (P.closedCarrier_inter_reach hG)

/-- Precisely the six structural fields of RibbonBudget Spherical, with its separate
ObjectPlanarity field left to the next task. -/
theorem ribbon_structure (hG : G.vertices = usedMarks G Finset.univ) :
    (∀ d, P.ribbon.origin (P.ribbon.rotation d) = P.ribbon.origin d) ∧
    (∀ d d', P.ribbon.origin d = P.ribbon.origin d' →
      ∃ n < Fintype.card (Dart E), (P.ribbon.rotation ^ n) d = d') ∧
    (∀ d, P.ribbon.side (P.ribbon.facePerm d) = P.ribbon.side d) ∧
    (∀ f, Fintype.card E = 0 ∨ ∃ d, P.ribbon.side d = f) ∧
    Budget.Connected P.ribbon.adj Finset.univ ∧
    ((P.ribbon.used Finset.univ).card +
      (∑ f : F, (2 - (P.ribbon.boundaryCount f : ℤ))) = (Fintype.card E : ℤ) + 2) :=
  ⟨P.ribbon_rotation_origin, P.ribbon_vertex_cycle, P.ribbon_side_cycle,
    P.ribbon_face_incident hG, P.ribbon_connected hG, P.ribbon_euler hG⟩

end Topo.ClassicalInputs.PlanarComplement
