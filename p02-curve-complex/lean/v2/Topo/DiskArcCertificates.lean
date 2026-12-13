import Topo.DiskArcModel

/-!
# Embedded-tree transport certificates

A two-edge packet is the tree x--qᵢ--q₍₁₋ᵢ₎, with two different edge slots.
Its common chart is a full-twist word. These certificates give a sufficient
condition for geometric interior disjointness; they do not purport to decide
all spoke--spoke intersections. Soundness in embedded discs is part of the
classical dictionary in the dependency ledger, using one base tree and homeomorphism
transport, not a universal-neighbour premise.
-/

noncomputable section

namespace Topo.DiskArc

universe u
variable {B : Type u}

def treeSeed (x : B) (i : Bool) : Bool → Seed B
  | false => .inner
  | true => .spoke x i

def treeRep (x : B) (i : Bool) (g : TwistWord) (slot : Bool) : TwoRep B :=
  ⟨treeSeed x i slot, g⟩

def RepDisjoint (a b : TwoRep B) : Prop :=
  ∃ (x : B) (i : Bool) (g : TwistWord) (s t : Bool),
    s ≠ t ∧ treeRep x i g s = a ∧ treeRep x i g t = b

theorem repDisjoint_symm {a b : TwoRep B} (h : RepDisjoint a b) : RepDisjoint b a := by
  obtain ⟨x, i, g, s, t, hst, hs, ht⟩ := h
  exact ⟨x, i, g, t, s, hst.symm, ht, hs⟩

@[simp] theorem transport_tree (h : TwistWord) (x : B) (i : Bool)
    (g : TwistWord) (s : Bool) :
    transport h (treeRep x i g s) = treeRep x i (h * g) s := rfl

/-- Homeomorphism transport preserves an already certified embedded tree. -/
theorem repDisjoint_transport (h : TwistWord) {a b : TwoRep B}
    (hab : RepDisjoint a b) : RepDisjoint (transport h a) (transport h b) := by
  obtain ⟨x, i, g, s, t, hst, rfl, rfl⟩ := hab
  exact ⟨x, i, h * g, s, t, hst, rfl, rfl⟩

def TwoCompatible (a b : TwoArc B) : Prop :=
  ∃ ra rb : TwoRep B, ra.arc = a ∧ rb.arc = b ∧ RepDisjoint ra rb

theorem twoCompatible_symm {a b : TwoArc B} (h : TwoCompatible a b) :
    TwoCompatible b a := by
  obtain ⟨ra, rb, ha, hb, hd⟩ := h
  exact ⟨rb, ra, hb, ha, repDisjoint_symm hd⟩

/-- Every normal-form representative of a non-core class admits a core
representative in its own chart. The arc class of that representative is fixed. -/
theorem core_disjoint_rep (w : TwoRep B) (hw : w.arc ≠ core) :
    ∃ r : TwoRep B, r.arc = core ∧ RepDisjoint r w := by
  rcases w with ⟨seed, g⟩
  cases seed with
  | inner => exact False.elim (hw rfl)
  | spoke x i =>
      exact ⟨treeRep x i g false, rfl, x, i, g, false, true,
        Bool.false_ne_true, rfl, rfl⟩

theorem core_spoke_compatible (x : B) (i : Bool) (g : TwistWord) :
    TwoCompatible core (.spoke x i g) := by
  exact ⟨treeRep x i g false, treeRep x i g true, rfl, rfl,
    x, i, g, false, true, Bool.false_ne_true, rfl, rfl⟩

/-- The k=2 part of Lemma 10.6 is proved from tree certificates. -/
theorem two_lemma106 : ∃ a : TwoArc B, IsInner a ∧
    ∀ w : TwoArc B, w ≠ a → TwoCompatible a w := by
  refine ⟨core, trivial, ?_⟩
  intro w hw
  obtain ⟨r, hr, hd⟩ := core_disjoint_rep (liftArc w) (by simpa using hw)
  exact ⟨r, liftArc w, hr, arc_lift w, hd⟩

def OneCompatible (a b : OneArc B) : Prop := a.1 ≠ b.1

theorem one_compatible_of_ne {a b : OneArc B} (h : a ≠ b) : OneCompatible a b := by
  intro he
  apply h
  rw [one_normal a, one_normal b, he]

/-- The k=1 star: all different edge classes have different boundary leaves. -/
theorem one_lemma106 [Nonempty B] : ∃ a : OneArc B,
    ∀ w : OneArc B, w ≠ a → OneCompatible a w := by
  exact ⟨oneArc (Classical.arbitrary B), fun _ hw ↦ one_compatible_of_ne hw.symm⟩

section Endpoints
variable [DecidableEq B]

theorem twoCompatible_ends_ne {a b : TwoArc B} (h : TwoCompatible a b) :
    twoEnds a ≠ twoEnds b := by
  obtain ⟨ra, rb, rfl, rfl, x, i, g, s, t, hst, rfl, rfl⟩ := h
  cases s <;> cases t
  · exact False.elim (hst rfl)
  · exact core_spoke_ends_ne x i g
  · exact (core_spoke_ends_ne x i g).symm
  · exact False.elim (hst rfl)

theorem twoCompatible_ne {a b : TwoArc B} (h : TwoCompatible a b) : a ≠ b := by
  intro he
  exact twoCompatible_ends_ne h (congrArg twoEnds he)

theorem oneCompatible_ends_ne {a b : OneArc B} (h : OneCompatible a b) :
    oneEnds a ≠ oneEnds b := by
  intro he
  exact h (congrArg Prod.fst (oneEnds_injective he))

end Endpoints

inductive Kind | one | two

def Arc (B : Type u) : Kind → Type u
  | .one => OneArc B
  | .two => TwoArc B

def Compatible (k : Kind) : Arc B k → Arc B k → Prop :=
  match k with
  | .one => OneCompatible
  | .two => TwoCompatible

def apex [Nonempty B] : (k : Kind) → Arc B k
  | .one => oneArc (Classical.arbitrary B)
  | .two => core

theorem apex_compatible [Nonempty B] (k : Kind) (w : Arc B k)
    (hw : w ≠ apex k) : Compatible k (apex k) w := by
  cases k with
  | one =>
      change OneArc B at w
      exact one_compatible_of_ne hw.symm
  | two =>
      change TwoArc B at w
      change w ≠ core at hw
      obtain ⟨r, hr, hd⟩ := core_disjoint_rep (liftArc w) (by
        rw [arc_lift]
        exact hw)
      exact ⟨r, liftArc w, hr, arc_lift w, hd⟩

/-- Concrete sanity check: winding zero and winding one have the same endpoint
pair, are distinct classes, and each admits a representative disjoint from the
same core class. -/
theorem two_winding_example (x : B) :
    windingArc x false 0 ≠ windingArc x false 1 ∧
    TwoCompatible core (windingArc x false 0) ∧
    TwoCompatible core (windingArc x false 1) := by
  exact ⟨windingArc_ne x false (by decide),
    core_spoke_compatible x false (turn 0), core_spoke_compatible x false (turn 1)⟩

theorem quotient_winding_example (x : B) :
    Quotient.mk (repSetoid B) (treeRep x false (turn 0) true) ≠
      Quotient.mk (repSetoid B) (treeRep x false (turn 1) true) := by
  intro h
  exact (two_winding_example x).1 ((representatives_same_class_iff _ _).mp h)

end Topo.DiskArc
