import Statements
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Finite connected regions of an incidence graph.  No planarity is used here. -/

namespace Topo.Budget

universe u
variable {A : Type u} [Fintype A] [DecidableEq A]

theorem walk_mem {adj : A → A → Prop} {active r : Finset A}
    (hr : Region adj active r) {a b : A} (ha : a ∈ r)
    (hab : Relation.ReflTransGen (Step adj active) a b) : b ∈ r := by
  induction hab with
  | refl => exact ha
  | @tail b c _ hbc ih => exact hr.2.2 b ih c hbc.2.1 hbc.2.2

theorem connected_subset_region {adj : A → A → Prop} {active r s : Finset A}
    (hc : Connected adj r) (hra : r ⊆ active) (hs : Region adj active s)
    {a : A} (har : a ∈ r) (has : a ∈ s) : r ⊆ s := by
  intro b hb
  apply walk_mem hs has
  exact Relation.ReflTransGen.mono (r := Step adj r) (p := Step adj active)
    (fun _ _ h ↦ ⟨hra h.1, hra h.2.1, h.2.2⟩) a b (hc.2 a har b hb)

theorem regions_eq_of_inter {adj : A → A → Prop} {active r s : Finset A}
    (hr : Region adj active r) (hs : Region adj active s)
    {a : A} (har : a ∈ r) (has : a ∈ s) : r = s := by
  exact Finset.Subset.antisymm
    (connected_subset_region hr.1 hr.2.1 hs har has)
    (connected_subset_region hs.1 hs.2.1 hr has har)

theorem regions_disjoint {adj : A → A → Prop} {active r s : Finset A}
    (hr : Region adj active r) (hs : Region adj active s) (hne : r ≠ s) :
    Disjoint r s := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact hne (regions_eq_of_inter hr hs ha hb)

/-- Components exist by finite reachability; no table or enumeration is assumed. -/
theorem exists_region (adj : A → A → Prop) (hsymm : Symmetric adj)
    (active : Finset A) {a : A} (ha : a ∈ active) :
    ∃ r, Region adj active r ∧ a ∈ r := by
  classical
  let r := active.filter (fun b ↦ Relation.ReflTransGen (Step adj active) a b)
  have mem : ∀ b, b ∈ r ↔ b ∈ active ∧
      Relation.ReflTransGen (Step adj active) a b := by
    intro b; exact Finset.mem_filter
  have ar : a ∈ r := (mem a).mpr ⟨ha, .refl⟩
  have reverse {b c : A} (h : Relation.ReflTransGen (Step adj active) b c) :
      Relation.ReflTransGen (Step adj active) c b := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, hsymm h.2.2⟩
  refine ⟨r, ⟨⟨⟨a, ar⟩, ?_⟩, Finset.filter_subset _ _, ?_⟩, ar⟩
  · intro b hb c hc
    have hbc := (reverse ((mem b).mp hb).2).trans ((mem c).mp hc).2
    -- Every vertex of this walk is reachable from `a`, hence belongs to `r`.
    have lift {x y : A} (hx : x ∈ r)
        (h : Relation.ReflTransGen (Step adj active) x y) :
        Relation.ReflTransGen (Step adj r) x y := by
      induction h with
      | refl => exact .refl
      | @tail y z hy hz ih =>
          have yr := (mem y).mpr ⟨hz.1, ((mem x).mp hx).2.trans hy⟩
          have zr := (mem z).mpr ⟨hz.2.1, (((mem x).mp hx).2.trans hy).tail hz⟩
          exact ih.tail ⟨yr, zr, hz.2.2⟩
    exact lift hb hbc
  · intro b hb c hc hbc
    exact (mem c).mpr ⟨hc, ((mem b).mp hb).2.tail
      ⟨((mem b).mp hb).1, hc, hbc⟩⟩

/-- An executable spanning-tree certificate suffices to certify connectedness. -/
theorem connected_of_rank (adj : A → A → Prop) (hsymm : Symmetric adj)
    (r : Finset A) (root : A) (depth : A → ℕ) (hroot : root ∈ r)
    (hparent : ∀ a ∈ r, a ≠ root →
      ∃ b ∈ r, depth b < depth a ∧ adj a b) : Connected adj r := by
  have toRoot : ∀ n a, depth a = n → a ∈ r →
      Relation.ReflTransGen (Step adj r) a root := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro a hn ha
        by_cases he : a = root
        · subst a; exact .refl
        obtain ⟨b, hb, hlt, hab⟩ := hparent a ha he
        exact (ih (depth b) (by omega) b rfl hb).head ⟨ha, hb, hab⟩
  have reverse {a b : A} (h : Relation.ReflTransGen (Step adj r) a b) :
      Relation.ReflTransGen (Step adj r) b a := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head ⟨h.2.1, h.1, hsymm h.2.2⟩
  refine ⟨⟨root, hroot⟩, ?_⟩
  intro a ha b hb
  exact (toRoot _ a rfl ha).trans (reverse (toRoot _ b rfl hb))

end Topo.Budget
