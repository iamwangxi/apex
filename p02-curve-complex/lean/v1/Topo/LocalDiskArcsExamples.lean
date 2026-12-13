import Topo.DiskTreeGeometry

/-! # Nonvacuous chart instances and endpoint-collapse counterexamples -/

noncomputable section
open Classical

namespace Topo.DiskArc.Examples

universe u
variable {B : Type u}

def modelInside (B : Type u) : Kind → Finset (B ⊕ Bool)
  | .one => {.inr false}
  | .two => {.inr false, .inr true}

def modelIncidence (k : Kind) :
    Incidence (graphComplex k (Compatible (B := B) k)) (B ⊕ Bool) Unit where
  ends := arcEnds k
  disjoint := Compatible k
  face := fun _ ↦ ()
  inside := fun _ ↦ modelInside B k
  endpoint_face := by intro a ha d q hq hd; cases d; rfl
  different_faces_disjoint := by intro a b ha hb hn; exact False.elim (hn rfl)
  edge_of_disjoint := by intro a b ha hb hd he; exact certified_pair k hd

/-- Both local chart types are inhabited, including their completeness and
certificate soundness fields. This is an algebraic fixture, not a sphere atlas. -/
def modelChart [Nonempty B] (k : Kind) : Chart (modelIncidence (B := B) k) () where
  Boundary := B
  boundary_nonempty := inferInstance
  kind := k
  mark := Function.Embedding.refl _
  embed := Function.Embedding.refl _
  vertex := graphComplex_vertex k (Compatible k)
  located := fun _ ↦ rfl
  endpoints := by intro a; simp [modelIncidence]
  first_inside := by cases k <;> simp [modelIncidence, modelInside]
  second_inside := by intro hk; subst k; simp [modelIncidence, modelInside]
  tree_sound := by intro a b h; exact h
  complete := by intro a ha hd; exact ⟨a, rfl⟩

theorem model_chart_cone [Nonempty B] (k : Kind) :
    (graphComplex k (Compatible (B := B) k)).IsConeVertex (modelChart k).apexVertex :=
  (modelChart k).cone (graphComplex_flag k (Compatible k))

theorem model_chart_contractible [Nonempty B] (k : Kind) :
    ContractibleSpace (graphComplex k (Compatible (B := B) k)).Realization :=
  (modelChart k).contractible (graphComplex_flag k (Compatible k))

def w₀ : TwoArc Bool := windingArc false false 0
def w₁ : TwoArc Bool := windingArc false false 1

theorem concrete_winding_sanity : w₀ ≠ w₁ ∧ twoEnds w₀ = twoEnds w₁ ∧
    TwoCompatible core w₀ ∧ TwoCompatible core w₁ := by
  obtain ⟨hne, h₀, h₁⟩ := two_winding_example false
  exact ⟨hne, rfl, h₀, h₁⟩

/-- An explicit failure of classification by endpoint pairs. -/
theorem endpoint_merging_invalid : ¬ Function.Injective (twoEnds (B := Bool)) := by
  intro h
  exact concrete_winding_sanity.1 (h concrete_winding_sanity.2.1)

/-- Two differently decorated core representatives normalize to the same
fixed quotient class, while the corresponding spokes remain distinct. -/
theorem same_core_class :
    Quotient.mk (repSetoid Bool) (treeRep false false (turn 0) false) =
      Quotient.mk (repSetoid Bool) (treeRep false false (turn 1) false) :=
  (representatives_same_class_iff _ _).mpr rfl

theorem different_spoke_classes :
    Quotient.mk (repSetoid Bool) (treeRep false false (turn 0) true) ≠
      Quotient.mk (repSetoid Bool) (treeRep false false (turn 1) true) :=
  quotient_winding_example false

end Topo.DiskArc.Examples
