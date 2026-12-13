import Topo.FareySlopes

/-! The canonical model is explicitly equivalent to primitive vectors modulo ±1. -/
noncomputable section
namespace Topo.Farey

theorem signEquivalent_symm {v w : Vec} (h : signEquivalent v w) : signEquivalent w v := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right
    rw [h]
    simp

theorem signEquivalent_trans {v w z : Vec}
    (h : signEquivalent v w) (k : signEquivalent w z) : signEquivalent v z := by
  rcases h with h | h <;> rcases k with k | k
  · exact Or.inl (h.trans k)
  · exact Or.inr (h.trans k)
  · right; rw [h, k]
  · left; rw [h, k]; simp

abbrev RawVertex := {v : Vec // Primitive v}

def signSetoid : Setoid RawVertex where
  r v w := signEquivalent v.1 w.1
  iseqv := ⟨fun _ ↦ Or.inl rfl, fun h ↦ signEquivalent_symm h,
    fun h k ↦ signEquivalent_trans h k⟩

def ProjectiveVertex := Quotient signSetoid

def canonical (v : RawVertex) : Vertex :=
  let h := normalized_exists_unique v.1 v.2
  ⟨Classical.choose h, (Classical.choose_spec h).1.1, (Classical.choose_spec h).1.2.1⟩

theorem canonical_sign (v : RawVertex) : signEquivalent (canonical v).1 v.1 :=
  (Classical.choose_spec (normalized_exists_unique v.1 v.2)).1.2.2

theorem canonical_eq {v w : RawVertex} (h : signEquivalent v.1 w.1) : canonical v = canonical w :=
  Subtype.ext (normalized_unique (canonical v).2.2 (canonical w).2.2
    (signEquivalent_trans (canonical_sign v)
      (signEquivalent_trans h (signEquivalent_symm (canonical_sign w)))))

def projectiveToVertex : ProjectiveVertex → Vertex := Quotient.lift canonical
  (fun _ _ h ↦ canonical_eq h)

def vertexToProjective (v : Vertex) : ProjectiveVertex := Quotient.mk signSetoid ⟨v.1, v.2.1⟩

def projectiveEquiv : ProjectiveVertex ≃ Vertex where
  toFun := projectiveToVertex
  invFun := vertexToProjective
  left_inv q := Quotient.inductionOn q (fun v ↦ Quotient.sound (canonical_sign v))
  right_inv v := Subtype.ext (normalized_unique
    (canonical ⟨v.1, v.2.1⟩).2.2 v.2.2 (canonical_sign ⟨v.1, v.2.1⟩))

def projectiveSlopeEquiv : ProjectiveVertex ≃ Option ℚ := projectiveEquiv.trans slopeEquiv

end Topo.Farey
