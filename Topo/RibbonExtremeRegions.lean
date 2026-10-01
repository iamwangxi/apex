import Topo.RibbonAtoms

/-! The fixed-model dictionary at both extremes, and therefore at every Q
for systems with at most one edge. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

@[simp] theorem retainedGraph_empty (G : ArcSystem E) : retainedGraph G ∅ = ∅ := by
  simp [retainedGraph, usedMarks]

theorem region_univ_of_connected {A : Type*} [Fintype A] [DecidableEq A]
    {adj : A → A → Prop} (hc : Budget.Connected adj Finset.univ)
    {r : Finset A} (hr : Budget.Region adj Finset.univ r) : r = Finset.univ := by
  obtain ⟨a, ha⟩ := hr.1.1
  apply Finset.eq_univ_of_forall
  intro b
  exact Budget.walk_mem hr ha (hc.2 a (Finset.mem_univ _) b (Finset.mem_univ _))

end Topo.RealRibbon

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

theorem realize_faceAtoms (hG : G.vertices = usedMarks G Finset.univ) (f : F) :
    P.realize (P.ribbon.faceAtoms f) = P.face f := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨har, hax⟩ := Set.mem_iUnion.mp ha
    change a ∈ P.ribbon.faceAtoms f at har
    cases a with
    | mark v =>
        obtain ⟨hv, hvf⟩ := (P.ribbon.mark_mem_faceAtoms f v).mp har
        have hvu : v ∉ P.ribbon.used Finset.univ := (Finset.mem_sdiff.mp hv).2
        have hmark := (P.ribbon_unusedFace hG v hvu f).mp hvf
        have hxv : x = mark v := hax
        exact hxv.symm ▸ hmark
    | edge e => exact False.elim (P.ribbon.edge_not_mem_faceAtoms f e har)
    | face g =>
        exact (P.ribbon.face_mem_faceAtoms f g).mp har ▸ hax.1
  · intro hx
    by_cases hm : x ∈ marks
    · obtain ⟨v, rfl⟩ := hm
      rw [P.mark_mem_realize]
      have hvu : v ∉ P.ribbon.used Finset.univ := by
        rw [ribbon_used, ← hG]
        exact fun h ↦ P.face_subset f hx ((mark_mem_graph G v).mpr h)
      exact (P.ribbon.mark_mem_faceAtoms f v).mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, hvu⟩,
        (P.ribbon_unusedFace hG v hvu f).mpr hx⟩
    · exact Set.mem_iUnion.mpr ⟨.face f, Set.mem_iUnion.mpr
        ⟨(P.ribbon.face_mem_faceAtoms f f).mpr rfl, ⟨hx, hm⟩⟩⟩

theorem fullDictionary_realize (hG : G.vertices = usedMarks G Finset.univ)
    (r : P.Regions Finset.univ) : (P.fullDictionary r).1 = P.realize r.1 := by
  obtain ⟨f, hf⟩ := P.fullRegionEquiv.surjective r
  subst r
  rw [P.fullDictionary_face]
  exact (P.realize_faceAtoms hG f).symm

@[simp] theorem active_empty : P.ribbon.active ∅ = Finset.univ := by
  ext a
  cases a <;> simp [Budget.Map.active, Budget.Map.Active, Budget.Map.used]

theorem empty_region_iff (hG : G.vertices = usedMarks G Finset.univ)
    (r : Finset (Budget.Atom E F)) : P.ribbon.IsRegion ∅ r ↔ r = Finset.univ := by
  constructor
  · intro hr
    apply region_univ_of_connected (P.ribbon_connected hG)
    simpa only [Budget.Map.IsRegion, active_empty] using hr
  · rintro rfl
    exact ⟨P.ribbon_connected hG, by simp, by simp⟩

def emptyDictionary (hG : G.vertices = usedMarks G Finset.univ) :
    P.Regions ∅ ≃ Components (retainedGraph G ∅)ᶜ := by
  letI := sphere_connected
  refine Equiv.ofBijective (fun _ ↦ ⟨Set.univ, ?_⟩) ?_
  · refine ⟨mark 0, by simp, ?_⟩
    simp [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  · constructor
    · intro r s _
      apply Subtype.ext
      exact ((P.empty_region_iff hG r.1).mp r.2).trans
        ((P.empty_region_iff hG s.1).mp s.2).symm
    · rintro ⟨C, x, hx, hC⟩
      refine ⟨⟨Finset.univ, (P.empty_region_iff hG _).mpr rfl⟩, ?_⟩
      apply Subtype.ext
      simpa [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ] using hC

theorem emptyDictionary_realize (hG : G.vertices = usedMarks G Finset.univ)
    (r : P.Regions ∅) : (P.emptyDictionary hG r).1 = P.realize r.1 := by
  have hr := (P.empty_region_iff hG r.1).mp r.2
  change Set.univ = P.realize r.1
  rw [hr]
  have hc := P.active_carriers_cover hG ∅
  simpa only [active_empty, retainedGraph_empty, Set.compl_empty, realize] using hc.symm

/-- A genuine every-Q result, using the same full model: a subsingleton edge
type has only the empty and full retained subsets. -/
theorem dictionary_all_subsingleton [Subsingleton E]
    (hG : G.vertices = usedMarks G Finset.univ) (Q : Finset E) :
    ∃ D : P.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
      ∀ r, (D r).1 = P.realize r.1 := by
  by_cases hQ : Q = ∅
  · subst Q
    exact ⟨P.emptyDictionary hG, P.emptyDictionary_realize hG⟩
  · have hU : Q = Finset.univ := by
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
      apply Finset.eq_univ_of_forall
      intro j
      exact Subsingleton.elim e j ▸ he
    subst Q
    rw [← P.graph_eq_retained hG]
    exact ⟨P.fullDictionary, P.fullDictionary_realize hG⟩

end Topo.ClassicalInputs.PlanarComplement
