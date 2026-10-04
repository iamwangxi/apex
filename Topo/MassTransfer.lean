import Topo.Cone
import Topo.Subcomplex
import Mathlib.Data.Finsupp.Weight
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-! # The explicit minimum-coordinate mass transfer

This is an algebraic operation on barycentric coordinates. Continuity into a
weak realization is obtained by factoring each prism through one finite face.
-/

noncomputable section
open Classical Topology Convexity

namespace Topo.Complex
universe u
variable {V : Type u}

/-- A coordinate-continuous map supported in one finite face is continuous. -/
theorem continuous_of_support_subset {X : Type*} [TopologicalSpace X]
    {K : Topo.Complex V} (s : K.Face) (f : X → K.Realization)
    (hs : ∀ x, (f x).1.weights.support ⊆ s.1)
    (hc : ∀ v, Continuous (fun x ↦ (f x).1.weights v)) : Continuous f := by
  have hr (x : X) := (K.mem_range_faceInclusion s (f x)).mpr (hs x)
  let g : X → StdSimplex ℝ s.1 := fun x ↦ Classical.choose (hr x)
  have hg (x : X) : K.faceInclusion s (g x) = f x := Classical.choose_spec (hr x)
  have hgc : Continuous g := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ s.1).continuous_iff]
    apply continuous_pi
    intro v
    have he : (fun x ↦ (g x).weights v) = fun x ↦ (f x).1.weights v.1 := by
      funext x
      rw [← hg x]
      exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective (g x).weights v).symm
    exact he ▸ hc v.1
  have he : f = K.faceInclusion s ∘ g := by funext x; exact (hg x).symm
  rw [he]
  exact (K.continuous_faceInclusion s).comp hgc

end Topo.Complex

namespace Topo.MassTransfer
universe u
variable {V : Type u}

/-- Minimum over the nonempty indexing face, including zero absent coordinates. -/
def minimum (S : Finset V) (hS : S.Nonempty) (w : StdSimplex ℝ V) : ℝ :=
  S.inf' hS w.weights

theorem minimum_nonneg (S : Finset V) (hS : S.Nonempty) (w : StdSimplex ℝ V) :
    0 ≤ minimum S hS w := by
  exact Finset.le_inf' hS w.weights fun v _ ↦ w.weights_nonneg v

theorem minimum_le (S : Finset V) (hS : S.Nonempty) (w : StdSimplex ℝ V)
    {v : V} (hv : v ∈ S) : minimum S hS w ≤ w.weights v :=
  Finset.inf'_le _ hv

theorem minimum_eq_zero_of_missing (S : Finset V) (hS : S.Nonempty)
    (w : StdSimplex ℝ V) (hn : ¬ S ⊆ w.weights.support) : minimum S hS w = 0 := by
  obtain ⟨v, hv, hnv⟩ := Finset.not_subset.mp hn
  have hz := Finsupp.notMem_support_iff.mp hnv
  exact le_antisymm (hz ▸ minimum_le S hS w hv) (minimum_nonneg S hS w)

def removed (S : Finset V) (c : ℝ) : V →₀ ℝ := ∑ v ∈ S, Finsupp.single v c

@[simp] theorem removed_apply (S : Finset V) (c : ℝ) (v : V) :
    removed S c v = if v ∈ S then c else 0 := by
  simp [removed, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem removed_degree (S : Finset V) (c : ℝ) :
    (removed S c).degree = (S.card : ℝ) * c := by
  simp [removed, map_sum, nsmul_eq_mul]

theorem removed_eq_smul (S : Finset V) (c : ℝ) :
    removed S c = c • ∑ v ∈ S, Finsupp.single v (1 : ℝ) := by
  change removed S c = c • removed S 1
  ext v
  simp only [Finsupp.smul_apply, smul_eq_mul, removed_apply]
  split_ifs <;> simp

/-- The exact formula `x - tm ∑ e_s + |S| tm e_a`. -/
def weights (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) : V →₀ ℝ :=
  w.weights - removed S ((t : ℝ) * minimum S hS w) +
    Finsupp.single a ((S.card : ℝ) * ((t : ℝ) * minimum S hS w))

/-- The manuscript's vector formula, literally as a finitely supported equality. -/
theorem weights_formula (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) :
    weights S hS a w t = w.weights -
      ((t : ℝ) * minimum S hS w) • (∑ v ∈ S, Finsupp.single v (1 : ℝ)) +
      ((S.card : ℝ) * ((t : ℝ) * minimum S hS w)) • Finsupp.single a 1 := by
  rw [weights, removed_eq_smul]
  simp [Finsupp.smul_single, smul_eq_mul]

theorem weights_apply (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) (v : V) :
    weights S hS a w t v = w.weights v -
      (if v ∈ S then (t : ℝ) * minimum S hS w else 0) +
      (if a = v then (S.card : ℝ) * ((t : ℝ) * minimum S hS w) else 0) := by
  simp [weights, Finsupp.single_apply]

theorem weights_nonneg (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) : 0 ≤ weights S hS a w t := by
  intro v
  change 0 ≤ weights S hS a w t v
  rw [weights_apply]
  have hm := minimum_nonneg S hS w
  have ht0 := t.2.1
  have ht1 := t.2.2
  have htm : 0 ≤ (t : ℝ) * minimum S hS w := mul_nonneg ht0 hm
  have htmle : (t : ℝ) * minimum S hS w ≤ minimum S hS w := by nlinarith
  have hp : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hw := w.weights_nonneg v
  by_cases hv : v ∈ S <;> by_cases ha : a = v <;> simp only [hv, ha, ite_true, ite_false]
  · have := minimum_le S hS w hv; nlinarith
  · have := minimum_le S hS w hv; linarith
  · nlinarith
  · simpa using hw

theorem weights_total (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) :
    (weights S hS a w t).sum (fun _ r ↦ r) = 1 := by
  change (weights S hS a w t).degree = 1
  rw [weights, map_add, map_sub, removed_degree, Finsupp.degree_single]
  change w.weights.sum (fun _ r ↦ r) - _ + _ = 1
  rw [w.total]
  ring

def simplex (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) : StdSimplex ℝ V where
  weights := weights S hS a w t
  nonneg := weights_nonneg S hS a w t
  total := weights_total S hS a w t

theorem support_subset (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (t : unitInterval) :
    (simplex S hS a w t).weights.support ⊆ insert a (S ∪ w.weights.support) := by
  intro v hv
  by_contra hn
  have hs : v ∉ S := by simpa using fun h ↦ hn (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have hw : v ∉ w.weights.support := fun h ↦ hn (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
  have ha : a ≠ v := fun h ↦ hn (h ▸ Finset.mem_insert_self _ _)
  have hz : (simplex S hS a w t).weights v = 0 := by
    rw [simplex, weights_apply, Finsupp.notMem_support_iff.mp hw]
    simp [hs, ha]
  exact Finsupp.mem_support_iff.mp hv hz

@[simp] theorem simplex_zero (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) : simplex S hS a w 0 = w := by
  apply StdSimplex.ext
  ext v
  simp [simplex, weights_apply]

theorem simplex_fixed (S : Finset V) (hS : S.Nonempty) (a : V)
    (w : StdSimplex ℝ V) (hn : ¬ S ⊆ w.weights.support) (t : unitInterval) :
    simplex S hS a w t = w := by
  apply StdSimplex.ext
  ext v
  simp [simplex, weights_apply, minimum_eq_zero_of_missing S hS w hn]

theorem endpoint_missing (S : Finset V) (hS : S.Nonempty) (a : V) (ha : a ∉ S)
    (w : StdSimplex ℝ V) : ¬ S ⊆ (simplex S hS a w 1).weights.support := by
  obtain ⟨v, hv, he⟩ := Finset.exists_mem_eq_inf' hS w.weights
  intro h
  have ha' : a ≠ v := fun h ↦ ha (h ▸ hv)
  have hz : (simplex S hS a w 1).weights v = 0 := by
    simp [simplex, weights_apply, hv, ha', minimum, ← he]
  exact Finsupp.mem_support_iff.mp (h hv) hz

end Topo.MassTransfer
