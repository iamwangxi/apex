import Topo.SphereCompatibility
import Topo.SphereSeparationFacts
import Topo.IsotopyExtension
import Mathlib.Topology.Homotopy.Basic

/-!
# Classical surface inputs, with their geometric content exposed

These declarations define propositions. They do not supply proofs of those
propositions and introduce no kernel assumptions. References, source scope,
and the work needed to derive the paper's results are in CLASSICAL-INPUTS.md.
No combinatorial model, distinguished face, or contraction is an input here.
-/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Three := EuclideanSpace ℝ (Fin 3)
abbrev Rectangle := unitInterval × unitInterval

def mid : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
def discCenter : ClosedDisc := ⟨0, by simp⟩
def discInside : Set ClosedDisc := {z | ‖z.1‖ < 1}
def discBoundary : Set ClosedDisc := {z | ‖z.1‖ = 1}

/-- Extra vertices are allowed: choosing all six marks adds isolated vertices;
choosing just the used marks gives the graph in the paper. -/
structure ArcSystem (E : Type*) [Fintype E] where
  arc : E → Arc
  vertices : Finset Mark
  endpoints_mem : ∀ e, (arc e).ends ⊆ vertices
  disjoint : ∀ e f, e ≠ f → Disjoint (arc e).interior (arc f).interior

namespace ArcSystem
variable {E : Type*} [Fintype E] (G : ArcSystem E)
def vertexSet : Set Space := mark '' (G.vertices : Set Mark)
def graph : Set Space := (⋃ e, (G.arc e).1) ∪ G.vertexSet
abbrev Vertex := {v : Mark // v ∈ G.vertices}
end ArcSystem

/-- The fixed octahedron has vertices ± coordinate vectors. Each of its eight
faces is specified by a common sign choice. Subdivision points may be arbitrary
real points on these faces; no straight chord of the round sphere is used. -/
def OctahedralFacePair (p q : Three) : Prop :=
  (∑ i : Fin 3, |p i|) = 1 ∧ (∑ i : Fin 3, |q i|) = 1 ∧
    ∃ sign : Fin 3 → ℝ, (∀ i, sign i = 1 ∨ sign i = -1) ∧
      (∀ i, 0 ≤ sign i * p i) ∧ (∀ i, 0 ≤ sign i * q i)

def radialSegment (p q : Three) : Set Space :=
  {x | ∃ t : unitInterval,
    ‖(1 - (t : ℝ)) • p + (t : ℝ) • q‖ • x.1 =
      (1 - (t : ℝ)) • p + (t : ℝ) • q}

/-- PL with respect to subdivisions of ONE fixed octahedral triangulation,
transported by radial projection to the actual round sphere. -/
def OctahedralPL (Z : Set Space) : Prop :=
  ∃ n : ℕ, ∃ p q : Fin n → Three,
    (∀ i, OctahedralFacePair (p i) (q i)) ∧ Z = ⋃ i, radialSegment (p i) (q i)

/-- C1: simultaneous relative tameness of a finite embedded graph.
The same ambient motion is used for every edge and fixes all six marks. -/
def RelativeTameness : Prop :=
  ∀ (E : Type) [Fintype E] (G : ArcSystem E),
    ∃ H : AmbientIsotopy marks, ∀ e, OctahedralPL (H.slice 1 '' (G.arc e).1)

def ArcSystem.map {E : Type} [Fintype E] (G : ArcSystem E) (h : FixedHomeomorph) :
    ArcSystem E where
  arc e := (G.arc e).map h
  vertices := G.vertices
  endpoints_mem e := by rw [Arc.map_ends]; exact G.endpoints_mem e
  disjoint e f hef := MarkedSphere.map_interiors_disjoint h (G.disjoint e f hef)

/-- All edges retain their own ambient-isotopy classes under the ONE taming
motion. No class is replaced by its endpoint pair. -/
theorem tame_system (h : RelativeTameness) {E : Type} [Fintype E] (G : ArcSystem E) :
    ∃ G' : ArcSystem E, (∀ e, OctahedralPL (G'.arc e).1) ∧
      ∀ e, AmbientIsotopic marks (G.arc e).1 (G'.arc e).1 := by
  obtain ⟨H, hH⟩ := h E G
  exact ⟨G.map (isotopySlice H 1), hH, fun e ↦ ⟨H, rfl⟩⟩

/-- Budget can start directly from SixMarkedSphereArcs's face witness, without a minimum-
intersection or simultaneous-realization theorem. Essentiality is retained. -/
theorem face_arcSystem (s : Finset MarkedSphere.Vertex) (hs : MarkedSphere.IsFace s) :
    ∃ G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s},
      (∀ e, ArcClass.mk (G.arc e) = e.1.1) ∧ ∀ e, Essential (G.arc e).1 := by
  obtain ⟨r, hr, hd⟩ := hs
  let G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s} := {
    arc := fun e ↦ (r e.1).1
    vertices := s.biUnion (fun v ↦ (r v).1.ends)
    endpoints_mem := fun e i hi ↦ Finset.mem_biUnion.mpr ⟨e.1, e.2, hi⟩
    disjoint := fun e f hef ↦ hd e.1 e.2 f.1 f.2
      (fun he ↦ hef (Subtype.ext he)) }
  exact ⟨G, fun e ↦ congrArg Subtype.val (hr e.1 e.2), fun e ↦ (r e.1).2⟩

/-- C2a: Jordan--Schoenflies, before any condition on marked points.
Both closed sides, and their boundary/interior identifications, are supplied. -/
structure JordanSides (Z : Set Space) where
  side : Bool → Set Space
  open_side : ∀ b, IsOpen (side b)
  connected_side : ∀ b, IsConnected (side b)
  disjoint : Disjoint (side false) (side true)
  cover : side false ∪ side true = Zᶜ
  boundary : ∀ b, frontier (side b) = Z
  closedSide : ∀ b, ClosedDisc ≃ₜ closure (side b)
  inside : ∀ b, Subtype.val '' (closedSide b '' discInside) = side b
  circle : ∀ b, Subtype.val '' (closedSide b '' discBoundary) = Z

def JordanSchoenflies : Prop :=
  ∀ f : C(Circle, Space), Function.Injective f → Nonempty (JordanSides (Set.range f))

/-- C2b: arbitrary embedded closed intervals, with no endpoint marking needed. -/
def ArcNonseparation : Prop :=
  ∀ f : C(unitInterval, Space), Function.Injective f → IsConnected (Set.range f)ᶜ

/-- A genuine disk patch, including how its intrinsic boundary sits in S².
This is a witness type, not a claim that arbitrary graph-face closures are disks. -/
structure DiskPatch (D : Set Space) where
  closed : IsClosed D
  chart : ClosedDisc ≃ₜ D
  inside : Subtype.val '' (chart '' discInside) = interior D
  boundary : Subtype.val '' (chart '' discBoundary) = frontier D

/-- The handle description is purely geometric: disks at vertices, disjoint
rectangular edge bands, exact attaching sides, graph core, and a deformation
retraction. It does not contain facts about a special two-vertex object. -/
structure RegularNeighborhood {E : Type} [Fintype E] (G : ArcSystem E) where
  carrier : Set Space
  closed : IsClosed carrier
  vertexDisk : G.Vertex → ClosedDisc → Space
  vertex_embedding : ∀ v, IsClosedEmbedding (vertexDisk v)
  vertex_inside : ∀ v, vertexDisk v '' discInside = interior (Set.range (vertexDisk v))
  vertex_boundary : ∀ v, vertexDisk v '' discBoundary = frontier (Set.range (vertexDisk v))
  vertex_center : ∀ v, vertexDisk v discCenter = mark v.1
  vertex_disjoint : ∀ v w, v ≠ w →
    Disjoint (Set.range (vertexDisk v)) (Set.range (vertexDisk w))
  tail : E → G.Vertex
  head : E → G.Vertex
  ends : ∀ e, (G.arc e).ends = {(tail e).1, (head e).1}
  band : E → Rectangle → Space
  band_embedding : ∀ e, IsClosedEmbedding (band e)
  band_disjoint : ∀ e f, e ≠ f → Disjoint (Set.range (band e)) (Set.range (band f))
  attach : ∀ e v, Set.range (band e) ∩ Set.range (vertexDisk v) =
    (if tail e = v then Set.range (fun t ↦ band e (0, t)) else ∅) ∪
    (if head e = v then Set.range (fun t ↦ band e (1, t)) else ∅)
  core : ∀ e, (G.arc e).1 \ (⋃ v, interior (Set.range (vertexDisk v))) =
    Set.range (fun t ↦ band e (t, mid))
  union : carrier = (⋃ v, Set.range (vertexDisk v)) ∪ ⋃ e, Set.range (band e)
  graph_inside : G.graph ⊆ interior carrier
  marks_exact : carrier ∩ marks = G.vertexSet
  retract : C(carrier, G.graph)
  retract_fixed : ∀ x : G.graph,
    retract ⟨x.1, interior_subset (graph_inside x.2)⟩ = x
  deformation : C(carrier × unitInterval, carrier)
  deformation_zero : ∀ x, deformation (x, 0) = x
  deformation_one : ∀ x, (deformation (x, 1)).1 = (retract x).1
  deformation_fixed : ∀ t (x : G.graph),
    (deformation (⟨x.1, interior_subset (graph_inside x.2)⟩, t)).1 = x.1

/-- C1r: regular neighborhoods can be chosen arbitrarily small after taming.
Unused marks are excluded by `marks_exact`, including in the empty-edge case. -/
def PLRegularNeighborhood : Prop :=
  ∀ (E : Type) [Fintype E] (G : ArcSystem E),
    (∀ e, OctahedralPL (G.arc e).1) →
    ∀ U : Set Space, IsOpen U → G.graph ⊆ U →
      ∃ N : RegularNeighborhood G, N.carrier ⊆ U

/-- A concrete genus-zero compact surface: the round sphere with `b` disjoint
open round caps removed. `b=0` is the sphere, `b=1` a disk, `b=2` an annulus.
Strict disjointness of CLOSED caps excludes pinched boundary components. -/
structure RoundHoledSphere (b : ℕ) where
  center : Fin b → Space
  radius : Fin b → ℝ
  positive : ∀ i, 0 < radius i
  small : ∀ i, radius i < 2
  disjoint : ∀ i j, i ≠ j →
    Disjoint (Metric.closedBall (center i) (radius i))
      (Metric.closedBall (center j) (radius j))

def RoundHoledSphere.carrier {b : ℕ} (P : RoundHoledSphere b) : Set Space :=
  (⋃ i, Metric.ball (P.center i) (P.radius i))ᶜ

def flip {E : Type} (d : E × Bool) : E × Bool := (d.1, !d.2)
/-- Each arbitrarily parametrized band may reverse the transverse orientation.
The choice belongs to the complement certificate, not to the input graph. -/
def sideCurve {E : Type} [Fintype E] {G : ArcSystem E}
    (N : RegularNeighborhood G) (sideChoice : E → Bool)
    (d : E × Bool) (t : unitInterval) : Space :=
  if d.2 then N.band d.1 (unitInterval.symm t, if sideChoice d.1 then 0 else 1)
  else N.band d.1 (t, if sideChoice d.1 then 1 else 0)
def origin {E : Type} [Fintype E] {G : ArcSystem E}
    (N : RegularNeighborhood G) (d : E × Bool) : G.Vertex :=
  if d.2 then N.head d.1 else N.tail d.1

/-- C3 output. Boundary circuits and complementary regions have DIFFERENT
index types. The latter group the former, so disconnected graphs are allowed.
An isolated vertex contributes a boundary circle with an empty dart walk. -/
structure PlanarComplement {E : Type} [Fintype E] {G : ArcSystem E}
    (N : RegularNeighborhood G) (F : Type) [Fintype F] where
  face : F → Set Space
  open_face : ∀ f, IsOpen (face f)
  connected_face : ∀ f, IsConnected (face f)
  faces_disjoint : ∀ f g, f ≠ g → Disjoint (face f) (face g)
  faces_cover : (⋃ f, face f) = G.graphᶜ
  piece : F → Set Space
  piece_closed : ∀ f, IsClosed (piece f)
  piece_interior : ∀ f, IsConnected (interior (piece f))
  pieces_disjoint : ∀ f g, f ≠ g → Disjoint (piece f) (piece g)
  pieces_cover : (⋃ f, piece f) = (interior N.carrier)ᶜ
  interiors_cover : (⋃ f, interior (piece f)) = N.carrierᶜ
  piece_face : ∀ f, interior (piece f) ⊆ face f
  piece_closure_face : ∀ f, piece f ⊆ closure (face f)
  boundaryCount : F → ℕ
  model : ∀ f, RoundHoledSphere (boundaryCount f)
  chart : ∀ f, piece f ≃ₜ (model f).carrier
  /- Only the OPEN graph face is charted here. This does not identify its
  closure with the closed complement piece: graph boundaries can repeat. -/
  faceChart : ∀ f, face f ≃ₜ interior (model f).carrier
  connected_graph_disks : IsConnected G.graph → ∀ f, boundaryCount f = 1
  boundaryParam : ∀ f, Fin (boundaryCount f) → C(Circle, Space)
  boundary_embedding : ∀ f i, IsClosedEmbedding (boundaryParam f i)
  model_boundary : ∀ f i,
    Subtype.val '' (chart f '' {x : piece f | x.1 ∈ Set.range (boundaryParam f i)}) =
      Metric.sphere ((model f).center i) ((model f).radius i)
  piece_boundary : ∀ f, frontier (piece f) = ⋃ i, Set.range (boundaryParam f i)
  boundary_disjoint : ∀ (b c : Σ f, Fin (boundaryCount f)), b ≠ c →
    Disjoint (Set.range (boundaryParam b.1 b.2)) (Set.range (boundaryParam c.1 c.2))
  neighborhood_boundary : frontier N.carrier = ⋃ f, frontier (piece f)
  /- Select band-side directions coherently with an orientation of the sphere.
  No orientation constraint is imposed on the supplied band parametrizations. -/
  sideChoice : E → Bool
  rotation : Equiv.Perm (E × Bool)
  rotation_origin : ∀ d, origin N (rotation d) = origin N d
  vertex_cycle : ∀ d d', origin N d = origin N d' →
    ∃ n : ℕ, (rotation ^ n) d = d'
  walk : (Σ f, Fin (boundaryCount f)) → Finset (E × Bool)
  walks_disjoint : ∀ b c, b ≠ c → Disjoint (walk b) (walk c)
  walks_cover : (⋃ b, (walk b : Set (E × Bool))) = Set.univ
  walk_orbit : ∀ b d, d ∈ walk b →
    walk b = (Finset.range (Fintype.card (E × Bool))).image
      (fun n ↦ ((rotation ∘ flip)^[n]) d)
  sector : (E × Bool) → C(unitInterval, Space)
  sector_vertex : ∀ d, Set.range (sector d) ⊆
    frontier (Set.range (N.vertexDisk (origin N (flip d))))
  sector_start : ∀ d, sector d 0 = sideCurve N sideChoice d 1
  sector_finish : ∀ d, sector d 1 = sideCurve N sideChoice (rotation (flip d)) 0
  walk_range : ∀ b, (walk b).Nonempty → Set.range (boundaryParam b.1 b.2) =
    ⋃ d ∈ (walk b : Set (E × Bool)), Set.range (sideCurve N sideChoice d) ∪ Set.range (sector d)
  empty_walk : ∀ b, walk b = ∅ ↔ ∃ v : G.Vertex,
    (∀ e, N.tail e ≠ v ∧ N.head e ≠ v) ∧
      Set.range (boundaryParam b.1 b.2) = frontier (Set.range (N.vertexDisk v))
  /- Euler additivity for the disk-band neighborhood glued to planar pieces.
  Each boundary circle has Euler characteristic zero. All vertices, including
  isolated ones, occur in the first term. No triangle assumption is present. -/
  euler : (G.vertices.card : ℤ) - (Fintype.card E : ℤ) +
    (∑ f, (2 - (boundaryCount f : ℤ))) = 2

def PlanarComplementTheorem : Prop :=
  ∀ (E : Type) [Fintype E] (G : ArcSystem E) (N : RegularNeighborhood G),
    ∃ n : ℕ, Nonempty (PlanarComplement N (Fin n))

/-- A partition by connected open sets gives exactly the actual complementary
components. This dictionary does not need to be another classical input. -/
theorem PlanarComplement.component {E : Type} [Fintype E] {G : ArcSystem E}
    {N : RegularNeighborhood G} {F : Type} [Fintype F]
    (P : PlanarComplement N F) (f : F) {x : Space} (hx : x ∈ P.face f) :
    connectedComponentIn G.graphᶜ x = P.face f := by
  let V : Set Space := ⋃ g : {g : F // g ≠ f}, P.face g.1
  have hv : IsOpen V := isOpen_iUnion (fun g ↦ P.open_face g.1)
  have hd : Disjoint (P.face f) V := by
    apply Set.disjoint_left.mpr
    intro y hy hyV
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hyV
    exact Set.disjoint_left.mp (P.faces_disjoint f g.1 g.2.symm) hy hg
  have hcover : P.face f ∪ V = G.graphᶜ := by
    rw [← P.faces_cover]
    ext y
    constructor
    · rintro (hy | hy)
      · exact Set.mem_iUnion.mpr ⟨f, hy⟩
      · obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨g.1, hg⟩
    · rintro hy
      obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hy
      by_cases hgf : g = f
      · exact Or.inl (hgf ▸ hg)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨g, hgf⟩, hg⟩)
  exact MarkedSphere.component_of_two_regions (P.open_face f) hv
    (P.connected_face f) hd hcover hx

/-- Ordinary relative path homotopy, with its two endpoints filled in.
This alone does NOT classify arcs with two interior marked endpoints when
other interior marks are present. See `ProperSegmentHomotopy` and C4d. -/
def SegmentHomotopy {Z Z' : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness Z') (D : Set Space) : Prop :=
  ∃ h : C(unitInterval × unitInterval, Space),
    (∀ s, h (s, 0) = a.param s) ∧ (∀ s, h (s, 1) = b.param s) ∧
    (∀ t, h (0, t) = a.param 0) ∧ (∀ t, h (1, t) = a.param 1) ∧
    (∀ s t, h (s, t) ∈ D) ∧
    ∀ s t, h (s, t) ∉ marks \ {mark a.first, mark a.last}

/-- Every intermediate arc interior avoids ALL marks, including its own
endpoints. The first coordinate is the arc parameter, the second is time.
No embedding or fixed endpoint tangent direction is required. -/
def SegmentInteriorAvoidsMarks (h : C(unitInterval × unitInterval, Space)) : Prop :=
  ∀ s t, s ≠ 0 → s ≠ 1 → h (s, t) ∉ marks

/-- Proper homotopy of marked arcs, as in Farb--Margalit §1.2.7.
Endpoints remain filled-in points, but an interior parameter can never hit
them. This is stronger than ordinary `SegmentHomotopy`. -/
def ProperSegmentHomotopy {Z Z' : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness Z') (D : Set Space) : Prop :=
  ∃ h : C(unitInterval × unitInterval, Space),
    (∀ s, h (s, 0) = a.param s) ∧ (∀ s, h (s, 1) = b.param s) ∧
    (∀ t, h (0, t) = a.param 0) ∧ (∀ t, h (1, t) = a.param 1) ∧
    (∀ s t, h (s, t) ∈ D) ∧ SegmentInteriorAvoidsMarks h

/-- Kernel-checked exclusion of endpoint crossings, for every mark and time. -/
theorem SegmentInteriorAvoidsMarks.ne_mark
    {h : C(unitInterval × unitInterval, Space)} (hh : SegmentInteriorAvoidsMarks h)
    {s : unitInterval} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (t : unitInterval) (i : Mark) :
    h (s, t) ≠ mark i := by
  intro he
  exact hh s t hs0 hs1 (he ▸ Set.mem_range_self i)

theorem SegmentInteriorAvoidsMarks.not_of_hits_mark
    {h : C(unitInterval × unitInterval, Space)} {s t : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) {i : Mark} (he : h (s, t) = mark i) :
    ¬ SegmentInteriorAvoidsMarks h :=
  fun hh ↦ hh.ne_mark hs0 hs1 t i he

theorem ProperSegmentHomotopy.toSegmentHomotopy {Z Z' D : Set Space}
    {a : SegmentWitness Z} {b : SegmentWitness Z'} (H : ProperSegmentHomotopy a b D) :
    SegmentHomotopy a b D := by
  obtain ⟨h, hsource, htarget, hstart, hfinish, hD, havoid⟩ := H
  refine ⟨h, hsource, htarget, hstart, hfinish, hD, ?_⟩
  intro s t hx
  by_cases hs0 : s = 0
  · subst s
    rw [hstart, a.start] at hx
    exact hx.2 (by simp)
  by_cases hs1 : s = 1
  · subst s
    rw [hfinish, a.finish] at hx
    exact hx.2 (by simp)
  exact havoid s t hs0 hs1 hx.1

theorem ProperSegmentHomotopy.refl {Z D : Set Space} (a : SegmentWitness Z)
    (hD : Z ⊆ D) : ProperSegmentHomotopy a a D := by
  refine ⟨⟨fun p ↦ a.param p.1, a.continuous.comp continuous_fst⟩,
    fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro s t
    exact hD (a.image.subset (Set.mem_range_self s))
  · exact fun s _ hs0 hs1 ↦ a.avoids s hs0 hs1

/-- The disk has exactly these two interior marks; boundary marks are allowed.
This is a geometric condition, not a uniqueness or cone conclusion. -/
def TwoEndpointInteriorMarks (D : Set Space) (p q : Mark) : Prop :=
  interior D ∩ marks = {mark p, mark q}

/-- In particular the three-interior-mark commutator example cannot satisfy C4d. -/
theorem TwoEndpointInteriorMarks.no_third_mark {D : Set Space} {p q r : Mark}
    (hD : TwoEndpointInteriorMarks D p q) (hrp : r ≠ p) (hrq : r ≠ q) :
    mark r ∉ interior D := by
  intro hr
  have hm : mark r ∈ ({mark p, mark q} : Set Space) :=
    hD ▸ (show mark r ∈ interior D ∩ marks from ⟨hr, Set.mem_range_self r⟩)
  rcases hm with hp | hq
  · exact hrp (mark_injective hp)
  · exact hrq (mark_injective hq)

def BasedCircleHomotopy {Z Z' : Set Space} (a : CircleWitness Z)
    (b : CircleWitness Z') (D : Set Space) : Prop :=
  ∃ h : C(Circle × unitInterval, Space),
    (∀ z, h (z, 0) = a.param z) ∧ (∀ z, h (z, 1) = b.param z) ∧
    (∀ t, h (1, t) = a.param 1) ∧ (∀ z t, h (z, t) ∈ D) ∧
    ∀ z t, h (z, t) ∉ marks \ {mark a.base}

def LocalIsotopic (D Z Z' : Set Space) : Prop :=
  AmbientIsotopic {x : D | x.1 ∈ marks ∪ frontier D}
    {x : D | x.1 ∈ Z} {x : D | x.1 ∈ Z'}

/-- C4i: interior endpoints on the marked sphere, with PROPER homotopy.
Ordinary path homotopy would forget endpoint braid information. -/
def InteriorEndpointIsotopy : Prop :=
  ∀ (Z Z' : Set Space) (a : SegmentWitness Z) (b : SegmentWitness Z'),
    a.first = b.first → a.last = b.last → ProperSegmentHomotopy a b Set.univ →
      AmbientIsotopic marks Z Z'

/-- C4d: a disk with EXACTLY TWO interior marks, namely the arc endpoints,
relative to its entire boundary. Ordinary homotopy is sufficient in this
special case; this is not a theorem for disks with a third interior mark. -/
def DiskInteriorEndpointIsotopy : Prop :=
  ∀ (D Z Z' : Set Space), DiskPatch D →
    ∀ (a : SegmentWitness Z) (b : SegmentWitness Z'),
      a.first = b.first → a.last = b.last →
      TwoEndpointInteriorMarks D a.first a.last →
      Z ⊆ interior D → Z' ⊆ interior D → SegmentHomotopy a b (interior D) →
        LocalIsotopic D Z Z'

/-- C4b: proper arcs with BOTH endpoints on the disk boundary. A half-bigon
at a marked boundary endpoint is allowed; the rest of the boundary is fixed. -/
def BoundaryEndpointIsotopy : Prop :=
  ∀ (D Z Z' : Set Space), DiskPatch D →
    ∀ (a : SegmentWitness Z) (b : SegmentWitness Z'),
      a.first = b.first → a.last = b.last → Z ⊆ D → Z' ⊆ D →
      mark a.first ∈ frontier D → mark a.last ∈ frontier D →
      Z \ marks ⊆ interior D → Z' \ marks ⊆ interior D →
      SegmentHomotopy a b D → LocalIsotopic D Z Z'

/-- C4m: one boundary endpoint, one filled-in interior endpoint. -/
def MixedEndpointIsotopy : Prop :=
  ∀ (D Z Z' : Set Space), DiskPatch D →
    ∀ (a : SegmentWitness Z) (b : SegmentWitness Z'),
      a.first = b.first → a.last = b.last → Z ⊆ D → Z' ⊆ D →
      mark a.first ∈ frontier D → mark a.last ∈ interior D →
      Z \ marks ⊆ interior D → Z' \ marks ⊆ interior D →
      SegmentHomotopy a b D → LocalIsotopic D Z Z'

/-- C4l: based embedded circles on the sphere, with the basepoint filled in. -/
def BasedLoopIsotopy : Prop :=
  ∀ (Z Z' : Set Space) (a : CircleWitness Z) (b : CircleWitness Z'),
    a.base = b.base → BasedCircleHomotopy a b Set.univ → AmbientIsotopic marks Z Z'

def DiskBasedLoopIsotopy : Prop :=
  ∀ (D Z Z' : Set Space), DiskPatch D →
    ∀ (a : CircleWitness Z) (b : CircleWitness Z'),
      a.base = b.base → Z ⊆ interior D → Z' ⊆ interior D →
      BasedCircleHomotopy a b (interior D) → LocalIsotopic D Z Z'

/-- C5a: a generic endpoint-accessibility tool. An open connected region on
the sphere is arcwise connected. It says nothing about any distinguished class. -/
def OpenArcwiseConnected : Prop :=
  ∀ U : Set Space, IsOpen U → IsConnected U →
    ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
      ∃ f : C(unitInterval, Space), Function.Injective f ∧ f 0 = x ∧ f 1 = y ∧
        Set.range f ⊆ U

/-- C5e: change of coordinates for labelled interior points of a disk.
The homeomorphism fixes the boundary; it TRANSPORTS the interior labels.
It is deliberately not asserted to fix `marks`, since those labels move. -/
def DiskPointTransport : Prop :=
  ∀ (D : Set Space), DiskPatch D → ∀ n : ℕ, ∀ p q : Fin n → D,
    Function.Injective p → Function.Injective q →
    (∀ i, (p i).1 ∈ interior D) → (∀ i, (q i).1 ∈ interior D) →
    ∃ h : D ≃ₜ D, (∀ x : D, x.1 ∈ frontier D → h x = x) ∧
      ∀ i, h (p i) = q i

/-- An unmarked disk bounded by subarcs, possibly with one marked corner.
This is a witness; existence is a separate minimal-position input below. -/
structure EmptyBigon (a b : Arc) where
  carrier : Set Space
  patch : DiskPatch carrier
  left : C(unitInterval, Space)
  right : C(unitInterval, Space)
  left_embedding : Function.Injective left
  right_embedding : Function.Injective right
  start : left 0 = right 0
  finish : left 1 = right 1
  left_on : Set.range left ⊆ a.1
  right_on : Set.range right ⊆ b.1
  meet : Set.range left ∩ Set.range right = {left 0, left 1}
  boundary : frontier carrier = Set.range left ∪ Set.range right
  empty_inside : Disjoint (interior carrier) (a.1 ∪ b.1 ∪ marks)
  boundary_marks : carrier ∩ marks ⊆ {left 0, left 1}
  crossing_corner : left 0 ∈ a.interior ∩ b.interior

/-- Crossing is specified by an actual embedded square chart: the two curves
are the horizontal and vertical middle lines in this entire closed chart. -/
def CrossesAt (a b : Arc) (x : Space) : Prop :=
  ∃ c : Rectangle → Space, IsClosedEmbedding c ∧ c (mid, mid) = x ∧
    Disjoint (Set.range c) marks ∧
    a.1 ∩ Set.range c = Set.range (fun t ↦ c (t, mid)) ∧
    b.1 ∩ Set.range c = Set.range (fun t ↦ c (mid, t))

def FiniteCrossings (a b : Arc) : Prop :=
  (a.interior ∩ b.interior).Finite ∧ ∀ x ∈ a.interior ∩ b.interior, CrossesAt a b x

/-- C5b: general position is only a TWO-curve perturbation, not a simultaneous
representative theorem. Overlaps can be removed by moving one curve. -/
def PairGeneralPosition : Prop :=
  ∀ a b : Arc, OctahedralPL a.1 → OctahedralPL b.1 →
    ∃ H : AmbientIsotopy marks, FiniteCrossings a (b.map (isotopySlice H 1))

/-- Finite-graph general position. It only makes crossings finite/transverse;
no pairwise compatibility or minimum-intersection conclusion is assumed. -/
def GraphGeneralPosition : Prop :=
  ∀ (E : Type) [Fintype E] (G : ArcSystem E),
    (∀ e, OctahedralPL (G.arc e).1) → ∀ a : Arc, OctahedralPL a.1 →
      ∃ H : AmbientIsotopy marks, ∀ e,
        FiniteCrossings (G.arc e) (a.map (isotopySlice H 1))

/-- C5c: the zero-intersection case of the bigon/half-bigon criterion.
Finite-system induction and obstacle control remain project obligations. -/
def BigonCriterion : Prop :=
  ∀ a b : Arc, FiniteCrossings a b →
    (∃ a' b' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      AmbientIsotopic marks b.1 b'.1 ∧ Disjoint a'.interior b'.interior) →
    (a.interior ∩ b.interior).Nonempty → Nonempty (EmptyBigon a b)

/-- C5d: a local cancellation supported in ANY suitable open neighborhood.
Only intersection count is decreased; no global family theorem is assumed. -/
def BigonCancellation : Prop :=
  ∀ a b : Arc, FiniteCrossings a b → ∀ W : EmptyBigon a b,
    ∀ U : Set Space, IsOpen U → W.carrier ⊆ U →
      U ∩ marks ⊆ {W.left 0, W.left 1} →
      ∃ H : AmbientIsotopy marks,
        (∀ t x, x ∉ U → H.slice t x = x) ∧
        FiniteCrossings (a.map (isotopySlice H 1)) b ∧
        ((a.map (isotopySlice H 1)).interior ∩ b.interior).ncard <
          (a.interior ∩ b.interior).ncard

/-- Proved conversion to the exact pre-existing SixMarkedSphereArcs classical interface. -/
theorem arcNonseparation_to_sphere (h : ArcNonseparation) : JordanArcNonseparation := by
  intro Z ⟨w⟩
  have hc := h ⟨w.param, w.continuous⟩ w.injective
  have hp := hc.isPreconnected
  change IsPreconnected (Set.range w.param)ᶜ at hp
  rwa [w.image] at hp

/-- Proved local-to-global transport; the only hypothesis is the LOCAL
isotopy itself. No chart provider or class injectivity is assumed. -/
theorem localIsotopic_global {D Z Z' : Set Space} (hD : IsClosed D)
    (hZ : Z ⊆ D) (hZ' : Z' ⊆ D) (h : LocalIsotopic D Z Z') :
    AmbientIsotopic marks Z Z' := by
  obtain ⟨H, hH⟩ := h
  refine ⟨H.extendByIdentity hD, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    have hzD : z ∈ D := hZ hz
    have hm : H.slice 1 ⟨z, hzD⟩ ∈ {x : D | x.1 ∈ Z'} := by
      rw [← hH]
      exact ⟨⟨z, hzD⟩, hz, rfl⟩
    change (H.extendByIdentity hD).slice 1 (⟨z, hzD⟩ : D).1 ∈ Z'
    rw [AmbientIsotopy.extendByIdentity_inside]
    exact hm
  · intro x hx
    have hxD : x ∈ D := hZ' hx
    have hm : (⟨x, hxD⟩ : D) ∈ H.slice 1 '' {z : D | z.1 ∈ Z} := by
      rw [hH]; exact hx
    obtain ⟨z, hz, he⟩ := hm
    refine ⟨z.1, hz, ?_⟩
    rw [AmbientIsotopy.extendByIdentity_inside]
    exact congrArg Subtype.val he

/-- The corrected two-point disk input really feeds the proved identity
extension. Its exact interior-mark hypothesis is retained by this bridge. -/
theorem DiskInteriorEndpointIsotopy.global (hC4d : DiskInteriorEndpointIsotopy)
    {D Z Z' : Set Space} (P : DiskPatch D)
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hfirst : a.first = b.first) (hlast : a.last = b.last)
    (hmarks : TwoEndpointInteriorMarks D a.first a.last)
    (hZ : Z ⊆ interior D) (hZ' : Z' ⊆ interior D)
    (H : SegmentHomotopy a b (interior D)) : AmbientIsotopic marks Z Z' :=
  localIsotopic_global P.closed (hZ.trans interior_subset) (hZ'.trans interior_subset)
    (hC4d D Z Z' P a b hfirst hlast hmarks hZ hZ' H)

/-- The two Jordan sides really are complementary connected components. -/
theorem JordanSides.component {Z : Set Space} (J : JordanSides Z) (b : Bool)
    {x : Space} (hx : x ∈ J.side b) : connectedComponentIn Zᶜ x = J.side b := by
  cases b
  · exact MarkedSphere.component_of_two_regions (J.open_side false) (J.open_side true)
      (J.connected_side false) J.disjoint J.cover hx
  · exact MarkedSphere.component_of_two_regions (J.open_side true) (J.open_side false)
      (J.connected_side true) J.disjoint.symm ((Set.union_comm ..).trans J.cover) hx

/-- Convert only an EXHIBITED unmarked Jordan side to SixMarkedSphereArcs's separation witness.
Finding such a side, or proving a graph boundary Jordan, is not assumed here. -/
def JordanSides.discSeparation {Z : Set Space} (J : JordanSides Z) (b : Bool)
    (hB : closure (J.side b) ∩ marks ⊆ Z) : DiscSeparation Z where
  U := J.side b
  V := J.side (!b)
  open_U := J.open_side b
  open_V := J.open_side (!b)
  connected_U := J.connected_side b
  connected_V := J.connected_side (!b)
  disjoint := by
    cases b with
    | false => exact J.disjoint
    | true => exact J.disjoint.symm
  complement := by
    cases b with
    | false => exact J.cover
    | true => exact (Set.union_comm ..).trans J.cover
  disc := ⟨(J.closedSide b).symm⟩
  boundary := J.boundary b
  no_marks := hB

theorem essential_no_empty_Jordan_side {Z : Set Space} (J : JordanSides Z)
    (he : Essential Z) (b : Bool) : ¬ (closure (J.side b) ∩ marks ⊆ Z) :=
  fun h ↦ he ⟨J.discSeparation b h⟩

end Topo.ClassicalInputs
