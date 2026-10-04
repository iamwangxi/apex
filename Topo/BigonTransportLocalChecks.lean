import Topo.BigonTransportTransport

/-!
The stationary bigon side has an open spectator-free neighborhood away
from its corners. This does not supply a collar at a shared marked endpoint.
-/

noncomputable section
open Set Topology

namespace Topo.BigonTransport
open MarkedSphere ClassicalInputs

theorem arc_isClosed (a : Arc) : IsClosed a.1 := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range
  · obtain ⟨w⟩ := hc
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range

theorem right_interior_not_marked {a b : Arc} (W : EmptyBigon a b)
    (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : W.right t ∉ marks := by
  intro hm
  have hf : W.right t ∈ frontier W.carrier := by
    rw [W.boundary]
    exact Or.inr (Set.mem_range_self t)
  have hd : W.right t ∈ W.carrier := by
    have hh := frontier_subset_closure hf
    simpa only [W.patch.closed.closure_eq] using hh
  have hc := W.boundary_marks ⟨hd, hm⟩
  rcases hc with hs | he
  · exact ht0 (W.right_embedding (hs.trans W.start))
  · exact ht1 (W.right_embedding (he.trans W.finish))

theorem spectator_misses_right_interior {a b c : Arc} (W : EmptyBigon a b)
    (hc : Disjoint c.interior b.interior)
    (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) : W.right t ∉ c.1 := by
  intro hx
  have hm := right_interior_not_marked W t ht0 ht1
  exact Set.disjoint_left.mp hc ⟨hx, hm⟩
    ⟨W.right_on (Set.mem_range_self t), hm⟩

theorem spectator_misses_crossing_corner {a b c : Arc} (W : EmptyBigon a b)
    (hc : Disjoint c.interior b.interior) : W.left 0 ∉ c.1 := by
  intro hx
  exact Set.disjoint_left.mp hc ⟨hx, W.crossing_corner.1.2⟩ W.crossing_corner.2

/-- At a shared endpoint one must construct an empty sector, rather than
ask for a whole neighborhood disjoint from the spectator. -/
theorem shared_corner_not_in_disjoint_set {a b c : Arc} (W : EmptyBigon a b)
    (hc : W.left 1 ∈ c.1) (V : Set Space) (hV : Disjoint V c.1) :
    W.left 1 ∉ V := fun hx ↦ Set.disjoint_left.mp hV hx hc

/-- A single open set avoids all spectators and contains the open right
side and the unmarked crossing corner. Shared marked corners are excluded. -/
theorem spectator_free_open_set {E : Type} [Finite E] {a b : Arc}
    (W : EmptyBigon a b) (c : E → Arc)
    (hc : ∀ e, Disjoint (c e).interior b.interior) :
    ∃ V : Set Space, IsOpen V ∧ W.left 0 ∈ V ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → W.right t ∈ V) ∧
      ∀ e, Disjoint V (c e).1 := by
  refine ⟨(⋃ e, (c e).1)ᶜ,
    (isClosed_iUnion_of_finite (fun e ↦ arc_isClosed (c e))).isOpen_compl, ?_, ?_, ?_⟩
  · intro hx
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    exact spectator_misses_crossing_corner W (hc e) he
  · intro t ht0 ht1 hx
    obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
    exact spectator_misses_right_interior W (hc e) t ht0 ht1 he
  · intro e
    exact Set.disjoint_left.mpr (fun _ hx he ↦ hx (Set.mem_iUnion.mpr ⟨e, he⟩))

/-- All unmarked intersections of the moving arc with the stationary family
form a finite set, ready to be used as vertices in a general graph interface. -/
theorem crossing_vertices_finite {E : Type} [Finite E] {a b : Arc}
    (hab : FiniteCrossings a b) (c : E → Arc)
    (hac : ∀ e, FiniteCrossings a (c e)) :
    (a.interior ∩ (b.interior ∪ ⋃ e, (c e).interior)).Finite := by
  rw [Set.inter_union_distrib_left, Set.inter_iUnion]
  exact hab.1.union (Set.finite_iUnion (fun e ↦ (hac e).1))

end Topo.BigonTransport
