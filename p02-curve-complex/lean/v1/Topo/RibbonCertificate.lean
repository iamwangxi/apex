import Topo.RibbonConnectivity

/-! Existence of the regular-neighborhood ribbon data, using exactly C1,
C1r and C3, and transport back through the chosen ambient motion. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

/-- One ambient motion, one neighborhood, and one C3 complement certificate.
This is constructed below, rather than taken as a classical proposition. -/
structure Certificate (G : ArcSystem E) where
  motion : AmbientIsotopy marks
  neighborhood : RegularNeighborhood ((tight G).map (isotopySlice motion 1))
  faceCount : ℕ
  complement : PlanarComplement neighborhood (Fin faceCount)

theorem certificate_exists (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (G : ArcSystem E) : Nonempty (Certificate G) := by
  obtain ⟨H, hH⟩ := c1 E (tight G)
  obtain ⟨N, _⟩ := c1r E ((tight G).map (isotopySlice H 1)) hH
    Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨n, P⟩ := c3 E _ N
  exact ⟨⟨H, N, n, Classical.choice P⟩⟩

def construct (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (G : ArcSystem E) : Certificate G :=
  Classical.choice (certificate_exists c1 c1r c3 G)

def componentsCongr {S T : Set Space} (h : S = T) : Components S ≃ Components T := by
  subst T
  exact Equiv.refl _

@[simp] theorem componentsCongr_set {S T : Set Space} (h : S = T) (C : Components S) :
    (componentsCongr h C).1 = C.1 := by subst T; rfl

namespace Certificate
variable {G : ArcSystem E} (C : Certificate G)

abbrev tamedSystem : ArcSystem E := (tight G).map (isotopySlice C.motion 1)

theorem tamed_tight : C.tamedSystem.vertices = usedMarks C.tamedSystem Finset.univ := by
  simp only [tamedSystem, ArcSystem.map, tight, usedMarks, Arc.map_ends]

instance faces_nonempty : Nonempty (Fin C.faceCount) :=
  C.complement.nonempty_faces C.tamed_tight

def model : Budget.Map E (Fin C.faceCount) := C.complement.ribbon

@[simp] theorem model_ends (e : E) : C.model.ends e = (G.arc e).ends := by
  rw [model, C.complement.ribbon_ends]
  exact Arc.map_ends _ _

@[simp] theorem model_used (Q : Finset E) : C.model.used Q = usedMarks G Q := by
  unfold Budget.Map.used usedMarks
  congr 1
  funext e
  exact C.model_ends e

theorem tamed_graph : C.tamedSystem.graph = C.motion.slice 1 '' retainedGraph G Finset.univ := by
  ext x
  simp only [tamedSystem, ArcSystem.map, tight, Arc.map, ArcSystem.graph,
    ArcSystem.vertexSet, retainedGraph, usedMarks]
  constructor
  · rintro (hx | ⟨v, hv, rfl⟩)
    · obtain ⟨e, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨y, Or.inl (Set.mem_iUnion.mpr ⟨e,
        Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hy⟩⟩), rfl⟩
    · exact ⟨mark v, Or.inr ⟨v, hv, rfl⟩, C.motion.fixed 1 _ ⟨v, rfl⟩⟩
  · rintro ⟨y, (hy | ⟨v, hv, rfl⟩), rfl⟩
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hy
      obtain ⟨_, hy⟩ := Set.mem_iUnion.mp he
      exact Or.inl (Set.mem_iUnion.mpr ⟨e, ⟨y, hy, rfl⟩⟩)
    · exact Or.inr ⟨v, hv, (C.motion.fixed 1 _ ⟨v, rfl⟩).symm⟩

def face (f : Fin C.faceCount) : Set Space :=
  C.motion.slice 1 ⁻¹' C.complement.face f

theorem face_open (f : Fin C.faceCount) : IsOpen (C.face f) :=
  (C.complement.open_face f).preimage (C.motion.slice 1).continuous

theorem face_connected (f : Fin C.faceCount) : IsConnected (C.face f) :=
  (C.motion.slice 1).isConnected_preimage.mpr (C.complement.connected_face f)

theorem faces_disjoint (f g : Fin C.faceCount) (h : f ≠ g) :
    Disjoint (C.face f) (C.face g) := (C.complement.faces_disjoint f g h).preimage _

theorem faces_cover : (⋃ f, C.face f) = (retainedGraph G Finset.univ)ᶜ := by
  simp only [face, ← Set.preimage_iUnion, C.complement.faces_cover, Set.preimage_compl,
    C.tamed_graph, (C.motion.slice 1).injective.preimage_image]

theorem face_subset (f : Fin C.faceCount) :
    C.face f ⊆ (retainedGraph G Finset.univ)ᶜ := by
  rw [← C.faces_cover]
  exact Set.subset_iUnion _ f

theorem component (f : Fin C.faceCount) {x : Space} (hx : x ∈ C.face f) :
    connectedComponentIn (retainedGraph G Finset.univ)ᶜ x = C.face f := by
  let V : Set Space := ⋃ g : {g : Fin C.faceCount // g ≠ f}, C.face g.1
  have hV : IsOpen V := isOpen_iUnion (fun g ↦ C.face_open g.1)
  have hd : Disjoint (C.face f) V := by
    apply Set.disjoint_left.mpr
    intro y hy hz
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hz
    exact Set.disjoint_left.mp (C.faces_disjoint f g.1 g.2.symm) hy hg
  have hc : C.face f ∪ V = (retainedGraph G Finset.univ)ᶜ := by
    rw [← C.faces_cover]
    ext y
    constructor
    · rintro (h | h)
      · exact Set.mem_iUnion.mpr ⟨f, h⟩
      · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨g.1, hg⟩
    · intro h
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp h
      by_cases hgf : g = f
      · exact Or.inl (hgf ▸ hg)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hgf⟩, hg⟩)
  exact component_of_two_regions (C.face_open f) hV (C.face_connected f) hd hc hx

def componentEquiv : Fin C.faceCount ≃ Components (retainedGraph G Finset.univ)ᶜ :=
  Equiv.ofBijective
    (fun f ↦ ⟨C.face f, by
      obtain ⟨x, hx⟩ := (C.face_connected f).nonempty
      exact ⟨x, C.face_subset f hx, C.component f hx⟩⟩)
    ⟨by
      intro f g h
      by_contra hn
      obtain ⟨x, hx⟩ := (C.face_connected f).nonempty
      have he : C.face f = C.face g := congrArg Subtype.val h
      exact Set.disjoint_left.mp (C.faces_disjoint f g hn) hx
        (he ▸ hx), by
      rintro ⟨D, x, hx, hD⟩
      rw [← C.faces_cover] at hx
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hx
      exact ⟨f, Subtype.ext ((C.component f hf).symm.trans hD)⟩⟩

def fullDictionary : C.complement.Regions Finset.univ ≃
    Components (retainedGraph G Finset.univ)ᶜ :=
  C.complement.fullRegionEquiv.symm.trans C.componentEquiv

@[simp] theorem componentEquiv_set (f : Fin C.faceCount) :
    (C.componentEquiv f).1 = C.face f := rfl

@[simp] theorem fullDictionary_face (f : Fin C.faceCount) :
    (C.fullDictionary (C.complement.fullRegionEquiv f)).1 = C.face f := by
  simp [fullDictionary]

theorem fullDictionary_marks (r : C.complement.Regions Finset.univ) (v : Mark) :
    v ∈ Budget.Map.inside r.1 ↔ mark v ∈ (C.fullDictionary r).1 := by
  obtain ⟨f, hf⟩ := C.complement.fullRegionEquiv.surjective r
  subst r
  rw [C.fullDictionary_face]
  change v ∈ Budget.Map.inside (C.complement.fullRegionEquiv f).1 ↔
    C.motion.slice 1 (mark v) ∈ C.complement.face f
  rw [C.motion.fixed 1 _ ⟨v, rfl⟩]
  simpa only [Budget.Map.inside, Finset.mem_filter, Finset.mem_univ, true_and,
    C.complement.fullDictionary_face] using
    C.complement.fullDictionary_marks C.tamed_tight (C.complement.fullRegionEquiv f) v

end Certificate

/-- C3 may be applied to each retained subsystem. This constructs its actual
component dictionary; it alone does not identify fixed-model deleted regions. -/
theorem retained_dictionary_exists (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (G : ArcSystem E) (Q : Finset E) :
    ∃ n, Nonempty (Fin n ≃ Components (retainedGraph G Q)ᶜ) := by
  let C := construct c1 c1r c3 (restrict G Q)
  refine ⟨C.faceCount, ?_⟩
  have h : retainedGraph (restrict G Q) Finset.univ = retainedGraph G Q := by
    ext x
    simp [retainedGraph, restrict, usedMarks]
  exact ⟨h ▸ C.componentEquiv⟩

end Topo.RealRibbon
