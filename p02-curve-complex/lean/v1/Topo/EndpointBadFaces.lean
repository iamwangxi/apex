import Topo.BadFiltration

/-! # Definition 8.2 as an instance of an arbitrary bad family -/

noncomputable section
open Classical

namespace Topo.BadFiltration
universe u v
variable {V : Type u} {E : Type v}

/-- The precise two clauses of Definition 8.2. Endpoint pairs may be represented
by any type `E`; only their equality is used. -/
def endpointFamily (loop : V → Prop) (ends : V → E) : Set (Finset V) :=
  {b | (∃ v, loop v ∧ b = {v}) ∨
    ∃ v w, v ≠ w ∧ ¬ loop v ∧ ¬ loop w ∧ ends v = ends w ∧ b = {v, w}}

def ofEndpoints (A : Complex V) (loop : V → Prop) (ends : V → E) : BadFiltration A :=
  ⟨endpointFamily loop ends⟩

@[simp] theorem mem_endpointFamily (loop : V → Prop) (ends : V → E) (b : Finset V) :
    b ∈ endpointFamily loop ends ↔
      (∃ v, loop v ∧ b = {v}) ∨
      ∃ v w, v ≠ w ∧ ¬ loop v ∧ ¬ loop w ∧ ends v = ends w ∧ b = {v, w} := Iff.rfl

/-- A vertex is bad exactly when it is a loop, or has a distinct non-loop
partner with the same endpoint pair in the current face. -/
theorem mem_bv_ofEndpoints (A : Complex V) (loop : V → Prop) (ends : V → E)
    (s : Finset V) (v : V) :
    v ∈ (ofEndpoints A loop ends).bv s ↔ v ∈ s ∧
      (loop v ∨ (¬ loop v ∧ ∃ w ∈ s, w ≠ v ∧ ¬ loop w ∧ ends w = ends v)) := by
  rw [mem_bv]
  constructor
  · rintro ⟨hvs, b, hb, hbs, hvb⟩
    refine ⟨hvs, ?_⟩
    rcases hb with ⟨w, hw, rfl⟩ | ⟨w, z, hwz, hw, hz, he, rfl⟩
    · simp only [Finset.mem_singleton] at hvb
      exact Or.inl (hvb ▸ hw)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hvb
      rcases hvb with rfl | rfl
      · exact Or.inr ⟨hw, z, hbs (by simp), hwz.symm, hz, he.symm⟩
      · exact Or.inr ⟨hz, w, hbs (by simp), hwz, hw, he⟩
  · rintro ⟨hvs, hl | ⟨hl, w, hws, hwv, hw, he⟩⟩
    · exact ⟨hvs, {v}, Or.inl ⟨v, hl, rfl⟩, by simpa, by simp⟩
    · exact ⟨hvs, {v, w}, Or.inr ⟨v, w, hwv.symm, hl, hw, he.symm, rfl⟩,
        by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption, by simp⟩

/-- `Y_0` consists of the faces without loops and without repeated endpoint pairs. -/
theorem mem_stage_zero_ofEndpoints (A : Complex V) (loop : V → Prop) (ends : V → E)
    (s : Finset V) :
    s ∈ ((ofEndpoints A loop ends).stage 0).faces ↔
      s ∈ A.faces ∧ (∀ v ∈ s, ¬ loop v) ∧
        (∀ v ∈ s, ∀ w ∈ s, ends v = ends w → v = w) := by
  simp only [mem_stage, Nat.le_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨hs, hb⟩
    have hn (v : V) : v ∉ (ofEndpoints A loop ends).bv s := by simp [hb]
    have hl : ∀ v ∈ s, ¬ loop v := by
      intro v hv hvloop
      exact hn v ((mem_bv_ofEndpoints A loop ends s v).mpr ⟨hv, Or.inl hvloop⟩)
    refine ⟨hs, hl, ?_⟩
    intro v hv w hw he
    by_contra hne
    exact hn v ((mem_bv_ofEndpoints A loop ends s v).mpr
      ⟨hv, Or.inr ⟨hl v hv, w, hw, Ne.symm hne, hl w hw, he.symm⟩⟩)
  · rintro ⟨hs, hl, he⟩
    refine ⟨hs, Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro v hv
    obtain ⟨hvs, hloop | ⟨_, w, hws, hwv, _, hends⟩⟩ :=
      (mem_bv_ofEndpoints A loop ends s v).mp hv
    · exact hl v hvs hloop
    · exact hwv (he w hws v hvs hends)

end Topo.BadFiltration
