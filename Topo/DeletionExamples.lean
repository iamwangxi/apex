import Topo.IndependentDeletion
import Topo.InfiniteBlocks

/-! Infinite separating vertices, and two minimal failures of the hypotheses. -/
noncomputable section
open Topology Convexity
namespace Topo.DeletionExamples
open Topo.Complex Topo.InfiniteBlocks
local instance deletionExamplesDecidableEq : DecidableEq Vertex := Classical.decEq _

def sep : Set Vertex := {v | ∃ n : ℕ, v = some (n, true)}

theorem infinite_sep : sep.Infinite := by
  have hi : Function.Injective (fun n : ℕ ↦ (some (n, true) : Vertex)) := by
    intro n m h
    simpa using h
  exact (Set.infinite_range_of_injective hi).mono (by rintro v ⟨n, rfl⟩; exact ⟨n, rfl⟩)

theorem independent_sep : bouquet.IndependentVertices sep := by
  rintro a ⟨n, rfl⟩ b ⟨m, rfl⟩ hne ⟨i, hi⟩
  have hn : n = i := (mem_triangle_some n i true).mp (hi (by simp))
  have hm : m = i := (mem_triangle_some m i true).mp (hi (by simp))
  exact hne (by rw [hn, hm])

theorem sep_link (n : ℕ) (hv : {some (n, true)} ∈ bouquet.faces) :
    bouquet.link (some (n, true)) hv = simplexOn {none, some (n, false)} := by
  apply ext_faces
  ext s
  constructor
  · rintro ⟨hnot, i, hi⟩
    have hn : n = i := (mem_triangle_some n i true).mp (hi (by simp))
    subst i
    intro v hv
    have hm := hi (Finset.mem_insert_of_mem hv)
    simp only [triangle, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | he
    · simp
    · simp
    · exact (hnot (he ▸ hv)).elim
  · intro hs
    refine ⟨?_, n, ?_⟩
    · intro hm
      have h := hs hm
      simp at h
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · simp [triangle]
      · have h := hs hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl <;> simp [triangle]

def infiniteDeformation : StrongDeformationRetract (bouquet.deletion_subset sep) :=
  bouquet.strongDeformationRetract_deletion sep independent_sep (fun v hv hvertex ↦ by
    obtain ⟨n, rfl⟩ := hv
    rw [sep_link n hvertex]
    apply contractible_of_coneVertex (a := none)
    exact fun s hs ↦ Finset.insert_subset (by simp) hs)

/-- The same complex has infinitely many incident triangles at its apex. -/
theorem infinite_nonlocal_example : sep.Infinite ∧
    Set.Infinite {s : Finset Vertex | s ∈ bouquet.faces ∧ none ∈ s ∧ s.card = 3} ∧
    Nonempty (StrongDeformationRetract (bouquet.deletion_subset sep)) :=
  ⟨infinite_sep, infinite_incident_triangles, ⟨infiniteDeformation⟩⟩

theorem no_deformation_to_delete_all {A : Type*} (K : Topo.Complex A)
    (hne : Nonempty K.Realization) :
    ¬ Nonempty (StrongDeformationRetract (K.deletion_subset Set.univ)) := by
  rintro ⟨D⟩
  obtain ⟨x⟩ := hne
  obtain ⟨a, ha⟩ := (D.homotopy (x, 1)).1.support_weights_nonempty
  exact (D.at_one x).2 a ha (Set.mem_univ a)

def edge : Topo.Complex Bool := simplexOn Finset.univ

theorem edge_link (a : Bool) (ha : {a} ∈ edge.faces) :
    edge.link a ha = pointComplex (!a) := by
  apply ext_faces
  ext s
  constructor
  · intro hs b hb
    have hba : b ≠ a := fun he ↦ hs.1 (he ▸ hb)
    cases a <;> cases b <;> simp_all
  · intro hs
    refine ⟨?_, Finset.subset_univ _⟩
    intro hm
    have hh := hs hm
    cases a <;> simp at hh

/-- Dropping independence fails even though every deleted link is a point. -/
theorem failure_without_independence :
    (∀ a (ha : {a} ∈ edge.faces), ContractibleSpace (edge.link a ha).Realization) ∧
    ¬ Nonempty (StrongDeformationRetract (edge.deletion_subset Set.univ)) := by
  refine ⟨?_, no_deformation_to_delete_all edge ?_⟩
  · intro a ha
    rw [edge_link a ha]
    infer_instance
  · exact ⟨edge.vertex false (Finset.subset_univ _)⟩

/-- Dropping link contractibility fails for the isolated vertex. -/
theorem failure_without_contractible_links :
    (pointComplex ()).IndependentVertices Set.univ ∧
    ¬ Nonempty (StrongDeformationRetract ((pointComplex ()).deletion_subset Set.univ)) := by
  refine ⟨?_, no_deformation_to_delete_all _ inferInstance⟩
  intro a _ b _ hne
  exact (hne (Subsingleton.elim a b)).elim

def isolatedLink : Topo.Complex Unit :=
  (pointComplex ()).link () (Finset.Subset.refl _)

theorem isolated_link_empty : isolatedLink = simplexOn ∅ := by
  apply ext_faces
  ext s
  constructor
  · intro hs a ha
    exact (hs.1 (Subsingleton.elim a () ▸ ha)).elim
  · intro hs
    have he : s = ∅ := Finset.subset_empty.mp hs
    subst s
    exact ⟨by simp, Finset.Subset.refl _⟩

theorem isolated_link_not_contractible : ¬ ContractibleSpace isolatedLink.Realization := by
  intro hC
  let : ContractibleSpace isolatedLink.Realization := hC
  obtain ⟨x⟩ := (inferInstance : Nonempty isolatedLink.Realization)
  obtain ⟨a, ha⟩ := x.1.support_weights_nonempty
  have hx := x.2
  have hfaces : isolatedLink.faces = (simplexOn (∅ : Finset Unit)).faces :=
    congrArg Topo.Complex.faces isolated_link_empty
  have hx0 : x.1.weights.support ∈ (simplexOn (∅ : Finset Unit)).faces :=
    Eq.mp (congrArg (fun F : Set (Finset Unit) ↦ x.1.weights.support ∈ F) hfaces) hx
  have : a ∈ (∅ : Finset Unit) := hx0 ha
  simp at this

end Topo.DeletionExamples
