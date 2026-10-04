import Topo.ClassicalInputs
import Topo.BudgetFaces
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Analysis.Normed.Module.Connected

/-! The geometric-to-ribbon construction. All surface existence hypotheses
are the unchanged ClassicalSurfaceInputs propositions. No object or Budget conclusion is assumed. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

variable {E : Type} [Fintype E]

def usedMarks (G : ArcSystem E) (Q : Finset E) : Finset Mark :=
  Q.biUnion (fun e ↦ (G.arc e).ends)

def retainedGraph (G : ArcSystem E) (Q : Finset E) : Set Space :=
  (⋃ e ∈ (Q : Set E), (G.arc e).1) ∪ mark '' (usedMarks G Q : Set Mark)

theorem retainedGraph_eq_arcs (G : ArcSystem E) (Q : Finset E) :
    retainedGraph G Q = ⋃ e ∈ (Q : Set E), (G.arc e).1 := by
  apply Set.union_eq_left.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  exact Set.mem_iUnion₂.mpr ⟨e, he, (mem_endpoints _ _).mp hve⟩

def restrict (G : ArcSystem E) (Q : Finset E) : ArcSystem {e : E // e ∈ Q} where
  arc e := G.arc e.1
  vertices := usedMarks G Q
  endpoints_mem e i hi := Finset.mem_biUnion.mpr ⟨e.1, e.2, hi⟩
  disjoint e f hef := G.disjoint e.1 f.1 (fun h ↦ hef (Subtype.ext h))

theorem restrict_graph (G : ArcSystem E) (Q : Finset E) :
    (restrict G Q).graph = retainedGraph G Q := by
  ext x
  simp [ArcSystem.graph, ArcSystem.vertexSet, restrict, retainedGraph]

def tight (G : ArcSystem E) : ArcSystem E where
  arc := G.arc
  vertices := usedMarks G Finset.univ
  endpoints_mem e i hi := Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, hi⟩
  disjoint := G.disjoint

theorem tight_graph (G : ArcSystem E) :
    (tight G).graph = retainedGraph G Finset.univ := by
  simp [tight, ArcSystem.graph, ArcSystem.vertexSet, retainedGraph]

theorem mark_mem_retainedGraph (G : ArcSystem E) (Q : Finset E) (v : Mark) :
    mark v ∈ retainedGraph G Q ↔ v ∈ usedMarks G Q := by
  simp only [retainedGraph, Set.mem_union, Set.mem_iUnion, Set.mem_image,
    Finset.mem_coe, usedMarks, Finset.mem_biUnion, Arc.ends, mem_endpoints]
  constructor
  · rintro (⟨e, he, hv⟩ | ⟨w, hw, h⟩)
    · exact ⟨e, he, hv⟩
    · exact mark_injective h ▸ hw
  · rintro ⟨e, he, hv⟩
    exact Or.inl ⟨e, he, hv⟩

theorem mark_mem_graph (G : ArcSystem E) (v : Mark) :
    mark v ∈ G.graph ↔ v ∈ G.vertices := by
  constructor
  · rintro (hv | ⟨w, hw, h⟩)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hv
      exact G.endpoints_mem e ((mem_endpoints _ _).mpr he)
    · exact mark_injective h ▸ hw
  · intro hv
    exact Or.inr ⟨v, hv, rfl⟩

theorem pow_bounded {A : Type} [Fintype A] (p : Equiv.Perm A) (a : A) (n : ℕ) :
    ∃ m < Fintype.card A, (p ^ m) a = (p ^ n) a := by
  let k := Function.minimalPeriod p a
  have hk : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts
    (p.injective.mem_periodicPts a)
  refine ⟨n % k, (Nat.mod_lt _ hk).trans_le Function.minimalPeriod_le_card, ?_⟩
  simpa only [Equiv.Perm.coe_pow] using
    (Function.iterate_mod_minimalPeriod_eq (f := p) (x := a) (n := n))

theorem pow_mem_orbit {A : Type} [Fintype A] [DecidableEq A]
    (p : Equiv.Perm A) (a : A) (n : ℕ) :
    (p ^ n) a ∈ (Finset.range (Fintype.card A)).image (fun m ↦ (p ^ m) a) := by
  obtain ⟨m, hm, he⟩ := pow_bounded p a n
  exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, he⟩

theorem retainedGraph_mono (G : ArcSystem E) {Q R : Finset E} (h : Q ⊆ R) :
    retainedGraph G Q ⊆ retainedGraph G R := by
  rintro x (hx | ⟨v, hv, rfl⟩)
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    obtain ⟨heQ, hx⟩ := Set.mem_iUnion.mp he
    exact Or.inl (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨h heQ, hx⟩⟩)
  · exact Or.inr ⟨v, Finset.biUnion_subset_biUnion_of_subset_left _ h hv, rfl⟩

/-- Literal sets of connected components, so the dictionary does not depend on
a quotient convention or on a choice of basepoint. -/
def Components (S : Set Space) :=
  {C : Set Space // ∃ x ∈ S, connectedComponentIn S x = C}

theorem sphere_connected : ConnectedSpace Space := by
  apply isConnected_iff_connectedSpace.mp
  apply isConnected_sphere
  · rw [← Module.finrank_eq_rank]
    norm_num
  · norm_num

end Topo.RealRibbon

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E]
variable {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : ClassicalInputs.PlanarComplement N F)

theorem face_subset (f : F) : P.face f ⊆ G.graphᶜ := by
  rw [← P.faces_cover]
  exact Set.subset_iUnion _ f

theorem face_injective : Function.Injective P.face := by
  intro f g h
  by_contra hn
  obtain ⟨x, hx⟩ := (P.connected_face f).nonempty
  exact Set.disjoint_left.mp (P.faces_disjoint f g hn) hx (h ▸ hx)

theorem face_exists {x : Space} (hx : x ∈ G.graphᶜ) : ∃ f, x ∈ P.face f := by
  rw [← P.faces_cover] at hx
  exact Set.mem_iUnion.mp hx

def componentEquiv : F ≃ Components G.graphᶜ :=
  Equiv.ofBijective
    (fun f ↦ ⟨P.face f, by
      obtain ⟨x, hx⟩ := (P.connected_face f).nonempty
      exact ⟨x, P.face_subset f hx, P.component f hx⟩⟩)
    ⟨fun _ _ h ↦ P.face_injective (congrArg Subtype.val h), by
      rintro ⟨C, x, hx, hC⟩
      obtain ⟨f, hf⟩ := P.face_exists hx
      exact ⟨f, Subtype.ext ((P.component f hf).symm.trans hC)⟩⟩

@[simp] theorem componentEquiv_set (f : F) :
    (P.componentEquiv f).1 = P.face f := rfl

theorem dart_boundary_exists (d : E × Bool) :
    ∃ b : Σ f, Fin (P.boundaryCount f), d ∈ P.walk b := by
  have h : d ∈ ⋃ b, (P.walk b : Set (E × Bool)) := P.walks_cover.symm ▸ Set.mem_univ d
  exact Set.mem_iUnion.mp h

def dartBoundary (d : E × Bool) : Σ f, Fin (P.boundaryCount f) :=
  Classical.choose (P.dart_boundary_exists d)

theorem mem_dartBoundary (d : E × Bool) : d ∈ P.walk (P.dartBoundary d) :=
  Classical.choose_spec (P.dart_boundary_exists d)

theorem dartBoundary_eq {d : E × Bool} {b : Σ f, Fin (P.boundaryCount f)}
    (h : d ∈ P.walk b) : P.dartBoundary d = b := by
  by_contra hn
  exact Finset.disjoint_left.mp (P.walks_disjoint _ _ hn) (P.mem_dartBoundary d) h

def side (d : E × Bool) : F := (P.dartBoundary d).1

theorem walk_eq_orbit {d : E × Bool} {b : Σ f, Fin (P.boundaryCount f)}
    (h : d ∈ P.walk b) :
    P.walk b = Budget.Map.orbit (Budget.Map.flip.trans P.rotation) d := by
  have hf : (Budget.Map.flip.trans P.rotation : E × Bool → E × Bool) =
      P.rotation ∘ ClassicalInputs.flip := rfl
  simpa only [Budget.Map.orbit, Equiv.Perm.coe_pow, hf] using P.walk_orbit b d h

theorem side_of_mem_walk {d : E × Bool} {b : Σ f, Fin (P.boundaryCount f)}
    (h : d ∈ P.walk b) : P.side d = b.1 := by
  simp [side, P.dartBoundary_eq h]

theorem side_cycle (d : E × Bool) :
    P.side ((Budget.Map.flip.trans P.rotation) d) = P.side d := by
  apply congrArg Sigma.fst
  apply P.dartBoundary_eq
  rw [P.walk_eq_orbit (P.mem_dartBoundary d)]
  exact pow_mem_orbit (Budget.Map.flip.trans P.rotation) d 1

include P in
theorem nonempty_faces (hG : G.vertices = usedMarks G Finset.univ) : Nonempty F := by
  by_cases hE : Nonempty E
  · obtain ⟨e⟩ := hE
    exact ⟨(P.dartBoundary (e, false)).1⟩
  · haveI : IsEmpty E := ⟨fun e ↦ hE ⟨e⟩⟩
    by_contra hF
    haveI : IsEmpty F := ⟨fun f ↦ hF ⟨f⟩⟩
    have he := P.euler
    simp [hG, usedMarks] at he

def faceAt (x : Space) (hx : x ∈ G.graphᶜ) : F := Classical.choose (P.face_exists hx)

theorem mem_faceAt (x : Space) (hx : x ∈ G.graphᶜ) : x ∈ P.face (P.faceAt x hx) :=
  Classical.choose_spec (P.face_exists hx)

def unusedFace [Nonempty F] (v : Mark) : F :=
  if h : v ∉ G.vertices then P.faceAt (mark v) (by
    exact fun hx ↦ h ((mark_mem_graph G v).mp hx)) else Classical.arbitrary F

theorem unusedFace_spec [Nonempty F] {v : Mark} (hv : v ∉ G.vertices) :
    mark v ∈ P.face (P.unusedFace v) := by
  simp only [unusedFace, dif_pos hv]
  exact P.mem_faceAt _ _

def ribbon [Nonempty F] : Budget.Map E F where
  tail e := (N.tail e).1
  head e := (N.head e).1
  rotation := P.rotation
  side := P.side
  unusedFace := P.unusedFace

@[simp] theorem ribbon_ends [Nonempty F] (e : E) :
    P.ribbon.ends e = (G.arc e).ends := (N.ends e).symm

@[simp] theorem ribbon_used [Nonempty F] (Q : Finset E) :
    P.ribbon.used Q = usedMarks G Q := by
  unfold Budget.Map.used usedMarks
  congr 1
  funext e
  exact P.ribbon_ends e

@[simp] theorem ribbon_origin [Nonempty F] (d : E × Bool) :
    P.ribbon.origin d = (ClassicalInputs.origin N d).1 := by
  cases d with | mk e b => cases b <;> rfl

theorem ribbon_rotation_origin [Nonempty F] (d : E × Bool) :
    P.ribbon.origin (P.ribbon.rotation d) = P.ribbon.origin d := by
  rw [ribbon_origin, ribbon_origin]
  exact congrArg Subtype.val (P.rotation_origin d)

theorem ribbon_vertex_cycle [Nonempty F] (d d' : E × Bool)
    (h : P.ribbon.origin d = P.ribbon.origin d') :
    ∃ n < Fintype.card (Budget.Dart E), (P.ribbon.rotation ^ n) d = d' := by
  have ho : ClassicalInputs.origin N d = ClassicalInputs.origin N d' :=
    Subtype.ext (by simpa only [ribbon_origin] using h)
  obtain ⟨n, hn⟩ := P.vertex_cycle d d' ho
  obtain ⟨m, hm, hmn⟩ := pow_bounded P.rotation d n
  exact ⟨m, hm, hmn.trans hn⟩

theorem ribbon_side_cycle [Nonempty F] (d : E × Bool) :
    P.ribbon.side (P.ribbon.facePerm d) = P.ribbon.side d := P.side_cycle d

theorem ribbon_unusedFace [Nonempty F]
    (hG : G.vertices = usedMarks G Finset.univ) (v : Mark)
    (hv : v ∉ P.ribbon.used Finset.univ) (f : F) :
    P.ribbon.unusedFace v = f ↔ mark v ∈ P.face f := by
  have hvG : v ∉ G.vertices := by simpa only [hG, ribbon_used] using hv
  have hm := P.unusedFace_spec hvG
  constructor
  · intro h; exact h ▸ hm
  · intro hf
    by_contra hn
    exact Set.disjoint_left.mp (P.faces_disjoint _ _ hn) hm hf

theorem walk_nonempty (hG : G.vertices = usedMarks G Finset.univ)
    (b : Σ f, Fin (P.boundaryCount f)) : (P.walk b).Nonempty := by
  by_contra hn
  have he : P.walk b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨v, hv, _⟩ := (P.empty_walk b).mp he
  have hvu : v.1 ∈ usedMarks G Finset.univ := hG ▸ v.2
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hvu
  rw [N.ends] at he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with he | he
  · exact (hv e).1 (Subtype.ext he.symm)
  · exact (hv e).2 (Subtype.ext he.symm)

theorem walk_injective (hG : G.vertices = usedMarks G Finset.univ) :
    Function.Injective P.walk := by
  intro b c h
  by_contra hn
  obtain ⟨d, hd⟩ := P.walk_nonempty hG b
  exact Finset.disjoint_left.mp (P.walks_disjoint b c hn) hd (h ▸ hd)

theorem ribbon_boundaryCount [Nonempty F]
    (hG : G.vertices = usedMarks G Finset.univ) (f : F) :
    P.ribbon.boundaryCount f = P.boundaryCount f := by
  have hs : (Finset.univ.filter fun d ↦ P.side d = f).image
      (Budget.Map.orbit (Budget.Map.flip.trans P.rotation)) =
      Finset.univ.image (fun i : Fin (P.boundaryCount f) ↦ P.walk ⟨f, i⟩) := by
    ext w
    constructor
    · rintro hw
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
      have hsf := (Finset.mem_filter.mp hd).2
      have ho := P.walk_eq_orbit (P.mem_dartBoundary d)
      have hm := P.mem_dartBoundary d
      rcases hb : P.dartBoundary d with ⟨g, i⟩
      change (P.dartBoundary d).1 = f at hsf
      rw [hb] at hsf
      dsimp at hsf
      subst g
      rw [hb] at ho
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ho⟩
    · rintro hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨d, hd⟩ := P.walk_nonempty hG ⟨f, i⟩
      exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, P.side_of_mem_walk hd⟩, (P.walk_eq_orbit hd).symm⟩
  change ((Finset.univ.filter fun d ↦ P.side d = f).image
    (Budget.Map.orbit (Budget.Map.flip.trans P.rotation))).card = _
  rw [hs, Finset.card_image_of_injective]
  · simp
  · intro i j h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (P.walk_injective hG h)).2

theorem ribbon_euler [Nonempty F] (hG : G.vertices = usedMarks G Finset.univ) :
    (P.ribbon.used Finset.univ).card +
      (∑ f : F, (2 - (P.ribbon.boundaryCount f : ℤ))) = (Fintype.card E : ℤ) + 2 := by
  have he := P.euler
  simp only [ribbon_used, P.ribbon_boundaryCount hG, hG] at he ⊢
  omega

theorem boundaryCount_pos [Nonempty E] (f : F) : 0 < P.boundaryCount f := by
  letI := sphere_connected
  by_contra hn
  have hz : P.boundaryCount f = 0 := Nat.eq_zero_of_not_pos hn
  have hf : frontier (P.piece f) = ∅ := by
    rw [P.piece_boundary]
    simp [hz]
  have hp : P.piece f = Set.univ :=
    (isClopen_iff_frontier_eq_empty.mpr hf).eq_univ
      ((P.piece_interior f).nonempty.mono interior_subset)
  obtain ⟨e⟩ := ‹Nonempty E›
  have hx : mark (N.tail e).1 ∈ G.graph := Or.inr ⟨_, (N.tail e).2, rfl⟩
  have hi := N.graph_inside hx
  have hc : P.piece f ⊆ (interior N.carrier)ᶜ := by
    rw [← P.pieces_cover]
    exact Set.subset_iUnion _ f
  exact hc (by rw [hp]; trivial) hi

theorem ribbon_face_incident [Nonempty F]
    (hG : G.vertices = usedMarks G Finset.univ) (f : F) :
    Fintype.card E = 0 ∨ ∃ d, P.ribbon.side d = f := by
  by_cases hE : Nonempty E
  · letI := hE
    let i : Fin (P.boundaryCount f) := ⟨0, P.boundaryCount_pos f⟩
    obtain ⟨d, hd⟩ := P.walk_nonempty hG ⟨f, i⟩
    exact Or.inr ⟨d, P.side_of_mem_walk hd⟩
  · haveI : IsEmpty E := ⟨fun e ↦ hE ⟨e⟩⟩
    exact Or.inl (Fintype.card_eq_zero)

theorem face_of_closure {f g : F} {x : Space}
    (hx : x ∈ closure (P.face f)) (hg : x ∈ P.face g) : f = g := by
  by_contra hn
  have hsub : closure (P.face f) ⊆ (P.face g)ᶜ :=
    closure_minimal (P.faces_disjoint f g hn).subset_compl_right
      (P.open_face g).isClosed_compl
  exact hsub hx hg

theorem boundary_mem_face (b : Σ f, Fin (P.boundaryCount f))
    {x : Space} (hx : x ∈ Set.range (P.boundaryParam b.1 b.2)) : x ∈ P.face b.1 := by
  have hf : x ∈ frontier (P.piece b.1) := by
    rw [P.piece_boundary]
    exact Set.mem_iUnion.mpr ⟨b.2, hx⟩
  have hn : x ∈ frontier N.carrier := by
    rw [P.neighborhood_boundary]
    exact Set.mem_iUnion.mpr ⟨b.1, hf⟩
  have hxg : x ∈ G.graphᶜ := fun hg ↦ hn.2 (N.graph_inside hg)
  obtain ⟨g, hg⟩ := P.face_exists hxg
  have hp : x ∈ P.piece b.1 := (P.piece_closed b.1).closure_eq ▸ frontier_subset_closure hf
  have he := P.face_of_closure (P.piece_closure_face b.1 hp) hg
  exact he.symm ▸ hg

theorem sideCurve_mem_face (d : E × Bool) (t : unitInterval) :
    sideCurve N P.sideChoice d t ∈ P.face (P.side d) := by
  apply P.boundary_mem_face (P.dartBoundary d)
  rw [P.walk_range (P.dartBoundary d) ⟨d, P.mem_dartBoundary d⟩]
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr
    ⟨P.mem_dartBoundary d, Or.inl ⟨t, rfl⟩⟩⟩

theorem sideCurve_face_iff (d : E × Bool) (f : F) :
    Set.range (sideCurve N P.sideChoice d) ⊆ P.face f ↔ P.side d = f := by
  constructor
  · intro h
    by_contra hn
    exact Set.disjoint_left.mp (P.faces_disjoint _ _ hn)
      (P.sideCurve_mem_face d 0) (h ⟨0, rfl⟩)
  · rintro rfl x ⟨t, rfl⟩
    exact P.sideCurve_mem_face d t

def Regions [Nonempty F] (Q : Finset E) :=
  {r : Finset (Budget.Atom E F) // P.ribbon.IsRegion Q r}

def fullRegionEquiv [Nonempty F] : F ≃ P.Regions Finset.univ :=
  Equiv.ofBijective
    (fun f ↦ ⟨P.ribbon.faceAtoms f, P.ribbon.faceAtoms_region f⟩)
    ⟨fun _ _ h ↦ P.ribbon.faceAtoms_injective (congrArg Subtype.val h), by
      intro r
      obtain ⟨f, hf⟩ := P.ribbon.face_classification r.2
      exact ⟨f, Subtype.ext hf.symm⟩⟩

def fullDictionary [Nonempty F] : P.Regions Finset.univ ≃ Components G.graphᶜ :=
  P.fullRegionEquiv.symm.trans P.componentEquiv

@[simp] theorem fullDictionary_face [Nonempty F] (f : F) :
    (P.fullDictionary (P.fullRegionEquiv f)).1 = P.face f := by
  simp [fullDictionary]

theorem fullDictionary_marks [Nonempty F]
    (hG : G.vertices = usedMarks G Finset.univ) (r : P.Regions Finset.univ) (v : Mark) :
    v ∈ Budget.Map.inside r.1 ↔ mark v ∈ (P.fullDictionary r).1 := by
  obtain ⟨f, hf⟩ := P.fullRegionEquiv.surjective r
  subst r
  rw [P.fullDictionary_face]
  change v ∈ Budget.Map.inside (P.ribbon.faceAtoms f) ↔ _
  rw [P.ribbon.inside_faceAtoms]
  simp only [Finset.mem_filter, Budget.Map.unused, Finset.mem_sdiff, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hv, hf⟩
    exact (P.ribbon_unusedFace hG v hv f).mp hf
  · intro hf
    have hv : v ∉ P.ribbon.used Finset.univ := by
      rw [ribbon_used, ← hG]
      exact fun h ↦ P.face_subset f hf ((mark_mem_graph G v).mpr h)
    exact ⟨hv, (P.ribbon_unusedFace hG v hv f).mpr hf⟩

/-- Boundary adjacency means an actual side of the regular-neighborhood band
lies in the open graph component. -/
theorem fullDictionary_boundary [Nonempty F] (r : P.Regions Finset.univ) (e : E) :
    e ∈ P.ribbon.boundary Finset.univ r.1 ↔
      Set.range (sideCurve N P.sideChoice (e, false)) ⊆ (P.fullDictionary r).1 ∨
      Set.range (sideCurve N P.sideChoice (e, true)) ⊆ (P.fullDictionary r).1 := by
  obtain ⟨f, hf⟩ := P.fullRegionEquiv.surjective r
  subst r
  rw [P.fullDictionary_face]
  simp only [Budget.Map.boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  change Budget.Atom.face (P.side (e, false)) ∈ P.ribbon.faceAtoms f ∨
      Budget.Atom.face (P.side (e, true)) ∈ P.ribbon.faceAtoms f ↔ _
  rw [P.ribbon.face_mem_faceAtoms, P.ribbon.face_mem_faceAtoms,
    P.sideCurve_face_iff, P.sideCurve_face_iff]

end Topo.ClassicalInputs.PlanarComplement
