import Topo.FiltrationConeCriterion
import Topo.EndpointBadFaces
import Topo.ConeRelative
import Mathlib.Topology.LocallyFinite

/-! # Nontrivial finite and infinite examples, and the missing-cone counterexample -/

noncomputable section
open Topology Convexity

namespace Topo.StratifiedContractionExamples

def badFamily : Set (Finset ℕ) := {{1}, {2, 3}}
def isLoop (v : ℕ) : Prop := v = 1
def endpoints (v : ℕ) : ℕ := if v = 2 ∨ v = 3 then 2 else v

/-- Our examples are literally of the loop/equal-endpoint form of Definition 8.2. -/
theorem badFamily_eq_endpoints : badFamily = BadFiltration.endpointFamily isLoop endpoints := by
  ext b
  constructor
  · intro hb
    rcases hb with rfl | hb
    · exact Or.inl ⟨1, rfl, rfl⟩
    · have he : b = {2, 3} := Set.mem_singleton_iff.mp hb
      subst b
      exact Or.inr ⟨2, 3, by omega, by simp [isLoop], by simp [isLoop],
        by simp [endpoints], by ext n; simp⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, w, hne, _, _, he, rfl⟩)
    · change v = 1 at hv
      simp [badFamily, hv]
    · change (if v = 2 ∨ v = 3 then 2 else v) =
        (if w = 2 ∨ w = 3 then 2 else w) at he
      by_cases hv : v = 2 ∨ v = 3
      · by_cases hw : w = 2 ∨ w = 3
        · rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
          · exact False.elim (hne rfl)
          · change _ = {1} ∨ _ = {2, 3}
            right
            ext n
            simp
          · change _ = {1} ∨ _ = {2, 3}
            right
            ext n
            simp [or_comm]
          · exact False.elim (hne rfl)
        · simp only [hv, hw, ite_true, ite_false] at he
          exact False.elim (hw (Or.inl he.symm))
      · by_cases hw : w = 2 ∨ w = 3
        · simp only [hv, hw, ite_true, ite_false] at he
          exact False.elim (hv (Or.inl he))
        · simp only [hv, hw, ite_false] at he
          exact False.elim (hne he)

def filtration (A : Complex ℕ) : BadFiltration A := ⟨badFamily⟩

theorem filtration_eq_ofEndpoints (A : Complex ℕ) :
    filtration A = BadFiltration.ofEndpoints A isLoop endpoints := by
  unfold filtration BadFiltration.ofEndpoints
  rw [badFamily_eq_endpoints]

theorem apex_good (A : Complex ℕ) : ∀ b ∈ (filtration A).bad, 0 ∉ b := by
  intro b hb
  change b ∈ badFamily at hb
  simp only [badFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl <;> simp

theorem bounded (A : Complex ℕ) : ∀ s ∈ A.faces, ((filtration A).bv s).card ≤ 3 := by
  intro s _
  have hsub : (filtration A).bv s ⊆ {1, 2, 3} := by
    intro v hv
    obtain ⟨_, b, hb, _, hvb⟩ := (filtration A).mem_bv.mp hv
    change b ∈ badFamily at hb
    simp only [badFamily, Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hvb))
    · exact Finset.mem_insert_of_mem hvb
  exact (Finset.card_le_card hsub).trans (by decide)

theorem bv_loop (A : Complex ℕ) : (filtration A).bv {1} = {1} := by
  apply Finset.Subset.antisymm ((filtration A).bv_subset _)
  exact (filtration A).witness_subset_bv (by simp [filtration, badFamily]) (Finset.Subset.refl _)

theorem bv_pair (A : Complex ℕ) : (filtration A).bv {2, 3} = {2, 3} := by
  apply Finset.Subset.antisymm ((filtration A).bv_subset _)
  exact (filtration A).witness_subset_bv (by simp [filtration, badFamily]) (Finset.Subset.refl _)

def finiteComplex : Complex ℕ := Complex.simplexOn {0, 1, 2, 3}
abbrev finiteFiltration := filtration finiteComplex

theorem finite_cone : finiteFiltration.ConeHypothesis :=
  finiteFiltration.coneHypothesis_of_good_apex (a := 0)
    (by
      classical
      let : DecidableEq ℕ := fun a b ↦ Classical.propDecidable (a = b)
      intro s hs
      exact Finset.insert_subset (by simp) hs)
    (apex_good finiteComplex)

def finiteLoopIndex : finiteFiltration.LayerFace 0 :=
  ⟨⟨{1}, by simp [finiteComplex], bv_loop _⟩, by simp⟩

def finitePairIndex : finiteFiltration.LayerFace 1 :=
  ⟨⟨{2, 3}, by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    tauto, bv_pair _⟩, by decide⟩

theorem finite_good_proper : finiteFiltration.stage 0 ≠ finiteComplex := by
  intro he
  have hm : {1} ∈ (finiteFiltration.stage 0).faces := by rw [he]; simp [finiteComplex]
  have hc := hm.2
  rw [bv_loop] at hc
  simp at hc

def finiteRetraction : Complex.StrongDeformationRetract (finiteFiltration.stage_subset 0) :=
  finiteFiltration.strongDeformationRetraction 3 finite_cone (bounded finiteComplex)

/-- An infinite-dimensional full complex with only three potentially bad vertices. -/
def infiniteComplex : Complex ℕ where
  faces := Set.univ
  empty_mem := Set.mem_univ _
  downward _ _ := Set.mem_univ _

abbrev infiniteFiltration := filtration infiniteComplex

theorem infinite_cone : infiniteFiltration.ConeHypothesis :=
  infiniteFiltration.coneHypothesis_of_good_apex (a := 0)
    (by intro _ _; trivial) (apex_good infiniteComplex)

def infiniteLoopIndex : infiniteFiltration.LayerFace 0 :=
  ⟨⟨{1}, trivial, bv_loop _⟩, by simp⟩

def infinitePairIndex : infiniteFiltration.LayerFace 1 :=
  ⟨⟨{2, 3}, trivial, bv_pair _⟩, by decide⟩

theorem infinite_good_proper : infiniteFiltration.stage 0 ≠ infiniteComplex := by
  intro he
  have hm : {1} ∈ (infiniteFiltration.stage 0).faces := by rw [he]; trivial
  have hc := hm.2
  rw [bv_loop] at hc
  simp at hc

/-- Infinitely many edges incident to one vertex: combinatorial local finiteness fails. -/
theorem infinite_edges_at_apex :
    Set.Infinite {s : Finset ℕ | s ∈ infiniteComplex.faces ∧ s.card = 2 ∧ 0 ∈ s} := by
  let f : ℕ → Finset ℕ := fun n ↦ {0, n + 4}
  have hi : Function.Injective f := by
    intro n m he
    have hn : n + 4 ∈ f m := he ▸ (by simp [f])
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hn
    omega
  apply (Set.infinite_range_of_injective hi).mono
  rintro s ⟨n, rfl⟩
  refine ⟨trivial, ?_, by simp [f]⟩
  simp [f, show 0 ≠ n + 4 by omega]

def infiniteEdge (n : ℕ) : infiniteComplex.Face := ⟨{0, n + 4}, trivial⟩
def infiniteApex : infiniteComplex.Realization := infiniteComplex.vertex 0 trivial

theorem infiniteApex_mem_edgeRange (n : ℕ) :
    infiniteApex ∈ Set.range (infiniteComplex.faceInclusion (infiniteEdge n)) := by
  rw [infiniteComplex.mem_range_faceInclusion]
  simp [infiniteApex, Complex.vertex, infiniteEdge]

/-- The actual closed simplex images also fail topological local finiteness. -/
theorem not_locallyFinite_edgeRanges :
    ¬ LocallyFinite (fun n : ℕ ↦
      Set.range (infiniteComplex.faceInclusion (infiniteEdge n))) := by
  intro h
  have hf := h.point_finite infiniteApex
  have he : {n : ℕ | infiniteApex ∈
      Set.range (infiniteComplex.faceInclusion (infiniteEdge n))} = Set.univ :=
    Set.eq_univ_of_forall infiniteApex_mem_edgeRange
  rw [he] at hf
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite) hf

def infiniteRetraction : Complex.StrongDeformationRetract (infiniteFiltration.stage_subset 0) :=
  infiniteFiltration.strongDeformationRetraction 3 infinite_cone (bounded infiniteComplex)

/-- Only one vertex, and that vertex is a loop. -/
def counterComplex : Complex Unit := Complex.pointComplex ()
def counterFiltration : BadFiltration counterComplex :=
  BadFiltration.ofEndpoints counterComplex (fun _ ↦ True) (fun _ ↦ ())

theorem counter_bv (s : Finset Unit) : counterFiltration.bv s = s := by
  apply Finset.Subset.antisymm (counterFiltration.bv_subset s)
  intro v hv
  exact (BadFiltration.mem_bv_ofEndpoints counterComplex (fun _ ↦ True) (fun _ ↦ ()) s v).mpr
    ⟨hv, Or.inl trivial⟩

theorem counter_bound : ∀ s ∈ counterComplex.faces, (counterFiltration.bv s).card ≤ 1 := by
  intro s hs
  rw [counter_bv]
  exact (Finset.card_le_card hs).trans (by simp)

instance counter_good_empty : IsEmpty (counterFiltration.stage 0).Realization := by
  refine ⟨fun x ↦ ?_⟩
  have hc := x.2.2
  rw [counter_bv] at hc
  have he : x.1.weights.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hc)
  exact x.1.support_weights_nonempty.ne_empty he

/-- The proposed conclusion fails outright without the link cone hypothesis. -/
theorem counter_no_retraction :
    ¬ Nonempty (Complex.StrongDeformationRetract (counterFiltration.stage_subset 0)) := by
  rintro ⟨D⟩
  exact isEmptyElim (D.retraction (counterComplex.vertex () (by simp [counterComplex])))

theorem counter_no_cones : ¬ counterFiltration.ConeHypothesis := by
  intro h
  exact counter_no_retraction (counterFiltration.nonempty_strongDeformationRetraction 1 h counter_bound)

theorem counter_ambient_contractible : ContractibleSpace counterComplex.Realization :=
  counterComplex.contractible_of_coneVertex (a := ()) (by
    classical
    let : DecidableEq Unit := fun a b ↦ Classical.propDecidable (a = b)
    intro s hs
    exact Finset.insert_subset (by simp) hs)

theorem counter_good_not_contractible : ¬ ContractibleSpace (counterFiltration.stage 0).Realization := by
  intro h
  letI := h
  obtain ⟨x⟩ := (inferInstance : Nonempty (counterFiltration.stage 0).Realization)
  exact isEmptyElim x

end Topo.StratifiedContractionExamples
