import Topo.ClassicalInputs

/-!
# Unlabelled local sides at an open edge

The classical proposition below is an explicit extra input. It supplies no
face labels, no retained edge set, and no complementary-component dictionary.
Only open-edge points are quantified; graph vertices are excluded.
-/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere

/-- The consequences of a planar arc chart needed for propagation along an
open edge. The two flanks need not lie in different global components.
No orientation or parametrization of the edge is prescribed. -/
structure OpenEdgeLocalSides {E : Type} [Fintype E]
    (G : ArcSystem E) (e : E) (x : Space) where
  neighborhood : Set Space
  open_neighborhood : IsOpen neighborhood
  mem_neighborhood : x ∈ neighborhood
  flank : Bool → Set Space
  flank_preconnected : ∀ b, IsPreconnected (flank b)
  flank_subset : ∀ b, flank b ⊆ neighborhood \ G.graph
  cover : neighborhood \ G.graph ⊆ flank false ∪ flank true
  axis_closure : ∀ y, y ∈ (G.arc e).interior → y ∈ neighborhood →
    ∀ b, y ∈ closure (flank b)

/-- Reversing the transverse coordinate does not change the specification. -/
def OpenEdgeLocalSides.swap {E : Type} [Fintype E] {G : ArcSystem E} {e : E} {x : Space}
    (L : OpenEdgeLocalSides G e x) : OpenEdgeLocalSides G e x where
  neighborhood := L.neighborhood
  open_neighborhood := L.open_neighborhood
  mem_neighborhood := L.mem_neighborhood
  flank b := L.flank (!b)
  flank_preconnected b := L.flank_preconnected (!b)
  flank_subset b := L.flank_subset (!b)
  cover := by simpa only [Bool.not_false, Bool.not_true, Set.union_comm] using L.cover
  axis_closure y hy hyL b := L.axis_closure y hy hyL (!b)

/-- A property of the actual embedded graph, independent of a choice of
regular neighborhood or complement certificate. -/
def ArcSystem.OpenEdgeLocalFlatness {E : Type} [Fintype E] (G : ArcSystem E) : Prop :=
  ∀ (e : E) (x : Space), x ∈ (G.arc e).interior →
    Nonempty (OpenEdgeLocalSides G e x)

/-- C1e: local normal form for finite PL graphs, in the unlabelled side form.
Only a PL graph is quantified: C1 already supplies such a representative.
This is a proposition to pass explicitly, rather than a kernel assumption. -/
def OpenEdgeLocalFlatnessTheorem : Prop :=
  ∀ (E : Type) [Fintype E] (G : ArcSystem E),
    (∀ e, OctahedralPL (G.arc e).1) → G.OpenEdgeLocalFlatness

end Topo.ClassicalInputs
