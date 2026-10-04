import Topo.BigonTransportBigonTransport

/-!
# Finite embedded graphs and the frozen PLBigonSurgery classical interface

Edges have arbitrary endpoints. A circle is subdivided into interval edges;
the two incidences at its base vertex remain distinct. None of the input
propositions below asserts crossing control or constructs a surgery arc.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- A finite graph embedded in the actual marked sphere. Subdivision vertices
need not be marked. Loops are subdivided before entering this interface. -/
structure FiniteEmbeddedGraph (V E : Type) [Fintype V] [Fintype E] where
  vertex : V → Space
  vertex_injective : Function.Injective vertex
  edge : E → C(unitInterval, Space)
  edge_injective : ∀ e, Function.Injective (edge e)
  tail : E → V
  head : E → V
  endpoints_distinct : ∀ e, tail e ≠ head e
  start : ∀ e, edge e 0 = vertex (tail e)
  finish : ∀ e, edge e 1 = vertex (head e)
  vertex_only : ∀ e t, edge e t ∈ Set.range vertex → t = 0 ∨ t = 1
  interior_disjoint : ∀ e f, e ≠ f →
    Disjoint (edge e '' Set.Ioo (0 : unitInterval) 1)
      (edge f '' Set.Ioo (0 : unitInterval) 1)
  marks_are_vertices : marks ⊆ Set.range vertex

namespace FiniteEmbeddedGraph
variable {V E : Type} [Fintype V] [Fintype E] (G : FiniteEmbeddedGraph V E)

def carrier : Set Space := Set.range G.vertex ∪ ⋃ e, Set.range (G.edge e)

/-- Incidences distinguish both branches, even at a shared marked vertex. -/
abbrev Incidence (_G : FiniteEmbeddedGraph V E) := E × Bool

def origin (d : G.Incidence) : V := if d.2 then G.head d.1 else G.tail d.1

def branch (d : G.Incidence) : C(unitInterval, Space) :=
  if d.2 then ⟨G.edge d.1 ∘ unitInterval.symm,
    (G.edge d.1).continuous.comp unitInterval.continuous_symm⟩ else G.edge d.1

@[simp] theorem branch_zero (d : G.Incidence) : G.branch d 0 = G.vertex (G.origin d) := by
  rcases d with ⟨e, b⟩
  cases b <;> simp [branch, origin, G.start, G.finish]

theorem edge_closed (e : E) : IsClosed (Set.range (G.edge e)) :=
  ((G.edge e).continuous.isClosedEmbedding (G.edge_injective e)).isClosed_range

theorem carrier_closed : IsClosed G.carrier :=
  (Set.finite_range G.vertex).isClosed.union
    (isClosed_iUnion_of_finite fun e ↦ G.edge_closed e)

def IsPL : Prop := ∀ e, OctahedralPL (Set.range (G.edge e))

/-- Coordinate changes preserve the exact embedded graph, not just incidence. -/
def map (h : FixedHomeomorph) : FiniteEmbeddedGraph V E where
  vertex := h.1 ∘ G.vertex
  vertex_injective := h.1.injective.comp G.vertex_injective
  edge e := ⟨h.1 ∘ G.edge e, h.1.continuous.comp (G.edge e).continuous⟩
  edge_injective e := h.1.injective.comp (G.edge_injective e)
  tail := G.tail
  head := G.head
  endpoints_distinct := G.endpoints_distinct
  start e := congrArg h.1 (G.start e)
  finish e := congrArg h.1 (G.finish e)
  vertex_only e t ht := by
    obtain ⟨v, hv⟩ := ht
    exact G.vertex_only e t ⟨v, h.1.injective hv⟩
  interior_disjoint e f hef := by
    change Disjoint ((h.1 ∘ G.edge e) '' _) ((h.1 ∘ G.edge f) '' _)
    rw [Set.image_comp, Set.image_comp]
    exact Set.disjoint_image_of_injective h.1.injective (G.interior_disjoint e f hef)
  marks_are_vertices := by
    rintro x ⟨i, rfl⟩
    obtain ⟨v, hv⟩ := G.marks_are_vertices (Set.mem_range_self i)
    exact ⟨v, by simp only [Function.comp_apply, hv, h.2]⟩

/-- A project obligation, not a field of `ClassicalSurgeryInputs`. The graph
version must be derived from surface Schoenflies/taming, including stars. -/
def TamingStatement : Prop :=
  ∃ H : AmbientIsotopy marks, (G.map (isotopySlice H 1)).IsPL

end FiniteEmbeddedGraph

/-- A proper interval in the closed disk, with no marked-endpoint restriction. -/
structure ProperDiskArc where
  param : C(unitInterval, ClosedDisc)
  injective : Function.Injective param
  boundary_exact : ∀ t, param t ∈ discBoundary ↔ t = 0 ∨ t = 1

/-- The relative proper-arc form of planar Schoenflies. It only extends the
given endpoint-preserving correspondence; it does not select either arc. -/
def ProperDiskArcSchoenflies : Prop :=
  ∀ f g : ProperDiskArc, f.param 0 = g.param 0 → f.param 1 = g.param 1 →
    ∃ h : ClosedDisc ≃ₜ ClosedDisc,
      (∀ z ∈ discBoundary, h z = z) ∧ ∀ s, h (f.param s) = g.param s

/-- Alexander's disk theorem. This has no arcs, crossings or marked points. -/
def DiskAlexander : Prop :=
  ∀ h : ClosedDisc ≃ₜ ClosedDisc, (∀ z ∈ discBoundary, h z = z) →
    ∃ H : AmbientIsotopy discBoundary, H.slice 1 = h

/-- G0's only new classical parameters. Jordan--Schoenflies is the existing
surface input. Graph subdivision, collars and controlled arc selection are
project obligations, not additional fields. -/
structure ClassicalSurgeryInputs : Prop where
  jordan : JordanSchoenflies
  properArc : ProperDiskArcSchoenflies
  alexander : DiskAlexander

/-- The two restricted corners are genuine unmarked interior points. -/
def InteriorBigon {a b : Arc} (W : EmptyBigon a b) : Prop :=
  W.left 0 ∉ marks ∧ W.left 1 ∉ marks ∧ ¬ a.Loop

/-- The ordinary internal case of the exact C5s interface. Spectators may
share endpoints with each other, but not with either of the two surgery arcs. -/
def InteriorBigonSurgery : Prop :=
  ∀ a b : Arc, FiniteCrossings a b → ∀ W : EmptyBigon a b, InteriorBigon W →
    ∀ (E : Type) [Fintype E] (c : E → Arc),
      (∀ e, Disjoint (c e).interior b.interior) →
      (∀ e f, e ≠ f → Disjoint (c e).interior (c f).interior) →
      (∀ e, FiniteCrossings a (c e)) →
      (∀ e, Disjoint (c e).ends a.ends ∧ Disjoint (c e).ends b.ends) →
      ∀ U : Set Space, IsOpen U → W.carrier ⊆ U →
        U ∩ marks ⊆ {W.left 0, W.left 1} →
        ∃ H : AmbientIsotopy marks,
          (∀ t x, x ∉ U → H.slice t x = x) ∧
          FiniteCrossings (a.map (isotopySlice H 1)) b ∧
          crossingCount (a.map (isotopySlice H 1)) b < crossingCount a b ∧
          ∀ e, FiniteCrossings (a.map (isotopySlice H 1)) (c e) ∧
            CrossingEmbeds (a.map (isotopySlice H 1)) a (c e)

end Topo.PLBigonSurgery
