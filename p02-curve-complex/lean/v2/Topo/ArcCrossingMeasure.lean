import Topo.ArcFiniteRealization
import Mathlib.Data.Set.Card.Arithmetic

/-! # The actual geometric termination measure

This file checks that the sum used by the recursion is the cardinality of the
actual intersection with the obstacle union. Finiteness prevents `ncard` of an
infinite set from masquerading as zero.
-/

noncomputable section
open Set Topology Classical

namespace Topo.ClassicalInputs
open MarkedSphere

/-- Zero is equivalent to genuine disjointness only with the displayed
finiteness hypothesis. -/
theorem crossingCount_eq_zero_iff {a b : Arc} (hf : FiniteCrossings a b) :
    crossingCount a b = 0 ↔ Disjoint a.interior b.interior := by
  rw [crossingCount, Set.ncard_eq_zero hf.1, Set.disjoint_iff_inter_eq_empty]

theorem ArcSystem.totalCrossings_eq_zero_iff {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) (hf : ∀ e, FiniteCrossings a (G.arc e)) :
    G.totalCrossings a = 0 ↔ ∀ e, Disjoint a.interior (G.arc e).interior := by
  simp only [ArcSystem.totalCrossings, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact forall_congr' (fun e ↦ crossingCount_eq_zero_iff (hf e))

/-- Crossings with different obstacle labels are distinct geometric points,
because the OLD obstacle graph has disjoint interiors. -/
theorem ArcSystem.totalCrossings_eq_ncard {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) (hf : ∀ e, FiniteCrossings a (G.arc e)) :
    G.totalCrossings a = (a.interior ∩ ⋃ e, (G.arc e).interior).ncard := by
  have hu : (a.interior ∩ ⋃ e, (G.arc e).interior) =
      ⋃ e, a.interior ∩ (G.arc e).interior := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    aesop
  have hp : Pairwise (fun e f ↦ Disjoint (a.interior ∩ (G.arc e).interior)
      (a.interior ∩ (G.arc f).interior)) := by
    intro e f hef
    exact (G.disjoint e f hef).mono Set.inter_subset_right Set.inter_subset_right
  rw [hu, Set.ncard_iUnion_of_finite (fun e ↦ (hf e).1) hp]
  simp [ArcSystem.totalCrossings, crossingCount, finsum_eq_sum_of_fintype]

/-- The same descent is strict on the ACTUAL union intersection cardinality. -/
theorem ArcSystem.geometric_crossing_descent (hc : BigonCriterion)
    (hs : BigonSurgeryWithSpectators) {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc) (hf : ∀ e, FiniteCrossings a (G.arc e))
    (hd : ∀ e, Disjointable a (G.arc e))
    (hn : ¬ ∀ e, Disjoint a.interior (G.arc e).interior) :
    ∃ a' : Arc, AmbientIsotopic marks a.1 a'.1 ∧
      (∀ e, FiniteCrossings a' (G.arc e)) ∧
      (a'.interior ∩ ⋃ e, (G.arc e).interior).ncard <
        (a.interior ∩ ⋃ e, (G.arc e).interior).ncard := by
  obtain ⟨a', hi, hf', _, hlt⟩ := G.crossing_descent hc hs a hf hd hn
  exact ⟨a', hi, hf', by
    rw [← G.totalCrossings_eq_ncard a' hf', ← G.totalCrossings_eq_ncard a hf]
    exact hlt⟩

end Topo.ClassicalInputs
