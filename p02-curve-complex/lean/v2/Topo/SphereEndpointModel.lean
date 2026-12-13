import Topo.SphereArcComplex
import Topo.BudgetModel

/-! The genuine endpoint data for RibbonBudget. Rotation and complementary-face data
still have to be constructed from a simultaneous geometric representative. -/

noncomputable section
open Classical

namespace Topo.MarkedSphere

theorem Vertex.exists_endpoint_order (v : Vertex) :
    ∃ p : Mark × Mark, v.ends = {p.1, p.2} := by
  rcases v.ends_card with h1 | h2
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    exact ⟨(i, i), by simpa using hi⟩
  · obtain ⟨i, j, _, hij⟩ := Finset.card_eq_two.mp h2
    exact ⟨(i, j), hij⟩

/-- A chosen order is auxiliary data only, and does not change class equality. -/
def Vertex.endpointOrder (v : Vertex) : Mark × Mark :=
  Classical.choose v.exists_endpoint_order

def Vertex.tail (v : Vertex) : Mark := v.endpointOrder.1
def Vertex.head (v : Vertex) : Mark := v.endpointOrder.2

theorem Vertex.ends_pair (v : Vertex) : v.ends = {v.tail, v.head} :=
  Classical.choose_spec v.exists_endpoint_order

theorem Vertex.loop_iff_tail_eq_head (v : Vertex) : v.Loop ↔ v.tail = v.head := by
  change v.ends.card = 1 ↔ v.tail = v.head
  rw [v.ends_pair]
  by_cases h : v.tail = v.head
  · simp [h]
  · simp [Finset.card_pair h, h]

/-- This fills precisely the endpoint part of a RibbonBudget model. The arguments do
not assert that the rotation or face labels describe the sphere embedding. -/
def endpointModel (s : Finset Vertex) {R : Type*}
    (rotation : Equiv.Perm (Topo.Budget.Dart {v : Vertex // v ∈ s}))
    (side : Topo.Budget.Dart {v : Vertex // v ∈ s} → R)
    (unusedFace : Mark → R) : Topo.Budget.Map {v : Vertex // v ∈ s} R where
  tail e := e.1.tail
  head e := e.1.head
  rotation := rotation
  side := side
  unusedFace := unusedFace

theorem endpointModel_loop (s : Finset Vertex) {R : Type*}
    (rotation : Equiv.Perm (Topo.Budget.Dart {v : Vertex // v ∈ s}))
    (side : Topo.Budget.Dart {v : Vertex // v ∈ s} → R)
    (unusedFace : Mark → R) (e : {v : Vertex // v ∈ s}) :
    (endpointModel s rotation side unusedFace).Loop e ↔ e.1.Loop :=
  e.1.loop_iff_tail_eq_head.symm

theorem endpointModel_ends (s : Finset Vertex) {R : Type*}
    (rotation : Equiv.Perm (Topo.Budget.Dart {v : Vertex // v ∈ s}))
    (side : Topo.Budget.Dart {v : Vertex // v ∈ s} → R)
    (unusedFace : Mark → R) (e : {v : Vertex // v ∈ s}) :
    (endpointModel s rotation side unusedFace).ends e = e.1.ends :=
  e.1.ends_pair.symm

end Topo.MarkedSphere
