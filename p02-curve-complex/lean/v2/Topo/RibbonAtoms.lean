import Topo.RibbonConnectivity

/-! Exact geometric realizations of the fixed RibbonBudget atoms for every retained
edge set. The remaining issue is connectedness of these realized regions. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

def atomCarrier : Budget.Atom E F → Set Space
  | .mark v => {mark v}
  | .edge e => (G.arc e).interior
  | .face f => P.face f \ marks

@[simp] theorem mark_mem_atomCarrier (v : Mark) (a : Budget.Atom E F) :
    mark v ∈ P.atomCarrier a ↔ a = .mark v := by
  cases a with
  | mark w => simp [atomCarrier, mark_injective.eq_iff, eq_comm]
  | edge e => simp [atomCarrier, Arc.interior, marks]
  | face f => simp [atomCarrier, marks]

theorem atomCarrier_disjoint {a b : Budget.Atom E F} (h : a ≠ b) :
    Disjoint (P.atomCarrier a) (P.atomCarrier b) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  cases a with
  | mark v =>
      have hx : x = mark v := ha
      subst x
      exact h ((P.mark_mem_atomCarrier v b).mp hb).symm
  | edge e =>
      cases b with
      | mark v =>
          have hx : x = mark v := hb
          subst x
          have he := (P.mark_mem_atomCarrier v (.edge e)).mp ha
          cases he
      | edge j =>
          exact Set.disjoint_left.mp (G.disjoint e j (fun he ↦ h (congrArg Budget.Atom.edge he))) ha hb
      | face f =>
          exact P.face_subset f hb.1 (Or.inl (Set.mem_iUnion.mpr ⟨e, ha.1⟩))
  | face f =>
      cases b with
      | mark v =>
          have hx : x = mark v := hb
          subst x
          exact ha.2 ⟨v, rfl⟩
      | edge e =>
          exact P.face_subset f ha.1 (Or.inl (Set.mem_iUnion.mpr ⟨e, hb.1⟩))
      | face g =>
          exact Set.disjoint_left.mp (P.faces_disjoint f g
            (fun he ↦ h (congrArg Budget.Atom.face he))) ha.1 hb.1

theorem atomCarrier_unique {a b : Budget.Atom E F} {x : Space}
    (ha : x ∈ P.atomCarrier a) (hb : x ∈ P.atomCarrier b) : a = b := by
  by_contra hn
  exact Set.disjoint_left.mp (P.atomCarrier_disjoint hn) ha hb

include P in
theorem graph_eq_retained (hG : G.vertices = usedMarks G Finset.univ) :
    G.graph = retainedGraph G Finset.univ := by
  simp [ArcSystem.graph, ArcSystem.vertexSet, retainedGraph, hG]

/-- This uses the single full-system model, with Q varying. It is an exact
partition of the actual complement, before taking components on either side. -/
theorem active_carriers_cover (hG : G.vertices = usedMarks G Finset.univ) (Q : Finset E) :
    (⋃ a ∈ (P.ribbon.active Q : Set (Budget.Atom E F)), P.atomCarrier a) =
      (retainedGraph G Q)ᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨haQ, hax⟩ := Set.mem_iUnion.mp ha
    cases a with
    | mark v =>
        have hxv : x = mark v := hax
        subst x
        rw [Set.mem_compl_iff, mark_mem_retainedGraph]
        change Budget.Atom.mark v ∈ P.ribbon.active Q at haQ
        simpa only [P.ribbon.mem_active_mark, ribbon_used] using haQ
    | face f =>
        exact fun h ↦ P.face_subset f hax.1
          ((P.graph_eq_retained hG).symm ▸ retainedGraph_mono G (Finset.subset_univ Q) h)
    | edge e =>
        have heQ : e ∉ Q := (P.ribbon.mem_active_edge Q e).mp haQ
        rintro (hq | ⟨v, _, hv⟩)
        · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hq
          obtain ⟨hjQ, hxj⟩ := Set.mem_iUnion.mp hj
          have hjc : x ∈ (G.arc j).interior := ⟨hxj, hax.2⟩
          have he : e = j := by
            by_contra hn
            exact Set.disjoint_left.mp (G.disjoint e j hn) hax hjc
          exact heQ (he.symm ▸ hjQ)
        · exact hax.2 ⟨v, hv⟩
  · intro hx
    by_cases hm : x ∈ marks
    · obtain ⟨v, rfl⟩ := hm
      refine Set.mem_iUnion.mpr ⟨.mark v, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
      change Budget.Atom.mark v ∈ P.ribbon.active Q
      rw [P.ribbon.mem_active_mark, ribbon_used]
      exact fun h ↦ hx ((mark_mem_retainedGraph G Q v).mpr h)
    · by_cases hg : x ∈ G.graph
      · rcases hg with hg | ⟨v, _, hv⟩
        · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hg
          refine Set.mem_iUnion.mpr ⟨.edge e, Set.mem_iUnion.mpr ⟨?_, ⟨he, hm⟩⟩⟩
          change Budget.Atom.edge e ∈ P.ribbon.active Q
          rw [P.ribbon.mem_active_edge]
          intro heQ
          exact hx (Or.inl (Set.mem_iUnion.mpr ⟨e,
            Set.mem_iUnion.mpr ⟨heQ, he⟩⟩))
        · exact False.elim (hm ⟨v, hv⟩)
      · obtain ⟨f, hf⟩ := P.face_exists hg
        exact Set.mem_iUnion.mpr ⟨.face f, Set.mem_iUnion.mpr
          ⟨P.ribbon.mem_active_face Q f, ⟨hf, hm⟩⟩⟩

def realize (r : Finset (Budget.Atom E F)) : Set Space :=
  ⋃ a ∈ (r : Set (Budget.Atom E F)), P.atomCarrier a

@[simp] theorem mark_mem_realize (r : Finset (Budget.Atom E F)) (v : Mark) :
    mark v ∈ P.realize r ↔ Budget.Atom.mark v ∈ r := by
  simp [realize]

theorem realize_marks (r : Finset (Budget.Atom E F)) (v : Mark) :
    mark v ∈ P.realize r ↔ v ∈ Budget.Map.inside r := by
  simp [Budget.Map.inside]

theorem realize_subset_complement (hG : G.vertices = usedMarks G Finset.univ)
    {Q : Finset E} {r : Finset (Budget.Atom E F)} (hr : P.ribbon.IsRegion Q r) :
    P.realize r ⊆ (retainedGraph G Q)ᶜ := by
  rw [← P.active_carriers_cover hG Q]
  intro x hx
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
  obtain ⟨har, hax⟩ := Set.mem_iUnion.mp ha
  exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨hr.2.1 har, hax⟩⟩

include P in
theorem sideCurve_not_marks (d : E × Bool) (t : unitInterval) :
    sideCurve N P.sideChoice d t ∉ marks := by
  let b := P.dartBoundary d
  have hx : sideCurve N P.sideChoice d t ∈ Set.range (P.boundaryParam b.1 b.2) := by
    rw [P.walk_range b ⟨d, P.mem_dartBoundary d⟩]
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
      ⟨P.mem_dartBoundary d, Or.inl ⟨t, rfl⟩⟩⟩
  have hp : sideCurve N P.sideChoice d t ∈ frontier (P.piece b.1) := by
    rw [P.piece_boundary]
    exact Set.mem_iUnion.mpr ⟨b.2, hx⟩
  have hn : sideCurve N P.sideChoice d t ∈ frontier N.carrier := by
    rw [P.neighborhood_boundary]
    exact Set.mem_iUnion.mpr ⟨b.1, hp⟩
  intro hm
  have hnc : sideCurve N P.sideChoice d t ∈ N.carrier := N.closed.closure_eq ▸ hn.1
  have hv : sideCurve N P.sideChoice d t ∈ G.vertexSet := N.marks_exact ▸ ⟨hnc, hm⟩
  exact hn.2 (N.graph_inside (Or.inr hv))

theorem sideCurve_mem_realize (r : Finset (Budget.Atom E F))
    (d : E × Bool) (t : unitInterval) :
    sideCurve N P.sideChoice d t ∈ P.realize r ↔ Budget.Atom.face (P.side d) ∈ r := by
  have hc : sideCurve N P.sideChoice d t ∈ P.atomCarrier (.face (P.side d)) :=
    ⟨P.sideCurve_mem_face d t, P.sideCurve_not_marks d t⟩
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp h
    obtain ⟨har, hax⟩ := Set.mem_iUnion.mp ha
    exact P.atomCarrier_unique hax hc ▸ har
  · intro h
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨h, hc⟩⟩

/-- The mark and band-side semantics are already uniform in Q. Connectedness
and maximality of realize r are not claimed by this theorem. -/
theorem realize_boundary (Q : Finset E) (r : Finset (Budget.Atom E F)) (e : E) :
    e ∈ P.ribbon.boundary Q r ↔ e ∈ Q ∧
      (Set.range (sideCurve N P.sideChoice (e, false)) ⊆ P.realize r ∨
       Set.range (sideCurve N P.sideChoice (e, true)) ⊆ P.realize r) := by
  have hs (d : E × Bool) : Set.range (sideCurve N P.sideChoice d) ⊆ P.realize r ↔
      Budget.Atom.face (P.side d) ∈ r := by
    constructor
    · intro h
      exact (P.sideCurve_mem_realize r d 0).mp (h ⟨0, rfl⟩)
    · rintro h x ⟨t, rfl⟩
      exact (P.sideCurve_mem_realize r d t).mpr h
  simp only [Budget.Map.boundary, Finset.mem_filter, hs]
  rfl

end Topo.ClassicalInputs.PlanarComplement
