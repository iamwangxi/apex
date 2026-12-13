import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Setoid.Basic

/-!
# Local marked-disc arc normal forms

These are algebraic normal forms, not a definition of embedded subsets of R².
The geometric interpretation and its classical prerequisites are specified in
the dependency ledger In particular the free-group coordinate of a spoke is retained.
The group for an arc whose other punctures are absent is `FreeGroup Empty`;
the group for a spoke with one other puncture is `FreeGroup Unit`.
-/

noncomputable section

namespace Topo.DiskArc

universe u
variable {B : Type u}

abbrev TrivialWord := FreeGroup Empty
abbrev TwistWord := FreeGroup Unit

/-- Boundary-to-marked-point arc in a one-point disc. -/
abbrev OneArc (B : Type u) := B × TrivialWord

def oneArc (x : B) : OneArc B := (x, 1)

theorem trivial_word (g : TrivialWord) : g = 1 := Subsingleton.elim _ _

theorem one_normal (a : OneArc B) : a = oneArc a.1 := by
  exact Prod.ext rfl (trivial_word a.2)

/-- Lemma 10.2 in the normal-form model. -/
theorem one_unique (x : B) : ∃! a : OneArc B, a.1 = x := by
  refine ⟨oneArc x, rfl, ?_⟩
  intro a ha
  rw [one_normal a, ha]

/-- The two interior marks are labelled by Bool; reversing the order does not
create a second core class. The spokes keep their entire reduced word. -/
inductive TwoArc (B : Type u)
  | inner : TrivialWord → TwoArc B
  | spoke : B → Bool → TwistWord → TwoArc B

def core : TwoArc B := .inner 1

theorem inner_eq_core (g : TrivialWord) : TwoArc.inner g = (core : TwoArc B) := by
  rw [trivial_word g]
  rfl

def IsInner : TwoArc B → Prop
  | .inner _ => True
  | .spoke _ _ _ => False

/-- Lemma 10.4: precisely one (unoriented) interior-to-interior class. -/
theorem inner_unique : ∃! a : TwoArc B, IsInner a := by
  refine ⟨core, trivial, ?_⟩
  intro a ha
  cases a with
  | inner g => exact inner_eq_core g
  | spoke x i g => exact False.elim ha

def winding (g : TwistWord) : ℤ := FreeGroup.freeGroupUnitEquivInt g

def turn (n : ℤ) : TwistWord := FreeGroup.freeGroupUnitEquivInt.symm n

@[simp] theorem winding_turn (n : ℤ) : winding (turn n) = n :=
  FreeGroup.freeGroupUnitEquivInt.apply_symm_apply n

@[simp] theorem turn_winding (g : TwistWord) : turn (winding g) = g :=
  FreeGroup.freeGroupUnitEquivInt.symm_apply_apply g

theorem winding_injective : Function.Injective winding :=
  FreeGroup.freeGroupUnitEquivInt.injective

/-- A fixed endpoint pair has an integer torsor of classes, not one vertex. -/
def windingArc (x : B) (i : Bool) (n : ℤ) : TwoArc B := .spoke x i (turn n)

theorem windingArc_injective (x : B) (i : Bool) :
    Function.Injective (windingArc x i) := by
  intro n m h
  have hw : turn n = turn m := (TwoArc.spoke.inj h).2.2
  exact FreeGroup.freeGroupUnitEquivInt.symm.injective hw

theorem windingArc_ne (x : B) (i : Bool) {n m : ℤ} (h : n ≠ m) :
    windingArc x i n ≠ windingArc x i m := fun he ↦ h (windingArc_injective x i he)

theorem spoke_infinite (x : B) (i : Bool) :
    Set.Infinite (Set.range (windingArc x i)) :=
  Set.infinite_range_of_injective (windingArc_injective x i)

inductive Seed (B : Type u)
  | inner : Seed B
  | spoke : B → Bool → Seed B

/-- A template edge acted on by a reduced full-twist word. For a core edge the
word describes the transported representative, not a new arc class. -/
structure TwoRep (B : Type u) where
  seed : Seed B
  chart : TwistWord

def TwoRep.arc (a : TwoRep B) : TwoArc B :=
  match a.seed with
  | .inner => core
  | .spoke x i => .spoke x i a.chart

def liftArc : TwoArc B → TwoRep B
  | .inner _ => ⟨.inner, 1⟩
  | .spoke x i g => ⟨.spoke x i, g⟩

@[simp] theorem arc_lift (a : TwoArc B) : (liftArc a).arc = a := by
  cases a with
  | inner g => exact (inner_eq_core g).symm
  | spoke x i g => rfl

theorem arc_surjective : Function.Surjective (TwoRep.arc (B := B)) :=
  fun a ↦ ⟨liftArc a, arc_lift a⟩

/-- The normal-form isotopy relation on diagram representatives. Its geometric
correctness is a separate classical dictionary, not an extra Lean constant. -/
def repSetoid (B : Type u) : Setoid (TwoRep B) := Setoid.ker TwoRep.arc

abbrev DiagramClass (B : Type u) := Quotient (repSetoid B)

def classEquiv (B : Type u) : DiagramClass B ≃ TwoArc B where
  toFun := Quotient.lift TwoRep.arc (fun _ _ h ↦ h)
  invFun a := Quotient.mk (repSetoid B) (liftArc a)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro a
    apply Quotient.sound
    exact arc_lift a.arc
  right_inv := arc_lift

theorem representatives_same_class_iff (a b : TwoRep B) :
    Quotient.mk (repSetoid B) a = Quotient.mk (repSetoid B) b ↔ a.arc = b.arc :=
  Quotient.eq

def transport (g : TwistWord) (a : TwoRep B) : TwoRep B :=
  ⟨a.seed, g * a.chart⟩

@[simp] theorem transport_one (a : TwoRep B) : transport 1 a = a := by
  cases a
  simp [transport]

theorem transport_mul (g h : TwistWord) (a : TwoRep B) :
    transport (g * h) a = transport g (transport h a) := by
  simp [transport, mul_assoc]

theorem core_transport (g : TwistWord) :
    (transport g (⟨.inner, 1⟩ : TwoRep B)).arc = core := rfl

def reverseMarks : TwoArc B → TwoArc B
  | .inner g => .inner g
  | .spoke x i g => .spoke x (!i) g

@[simp] theorem reverseMarks_core : reverseMarks (core : TwoArc B) = core := rfl

section Endpoints
variable [DecidableEq B]

def oneEnds (a : OneArc B) : Finset (B ⊕ Unit) := {.inl a.1, .inr ()}

def twoEnds : TwoArc B → Finset (B ⊕ Bool)
  | .inner _ => {.inr false, .inr true}
  | .spoke x i _ => {.inl x, .inr i}

theorem oneEnds_injective : Function.Injective (oneEnds (B := B)) := by
  intro a b h
  have hx : (Sum.inl a.1 : B ⊕ Unit) ∈ oneEnds b := h ▸ (by simp [oneEnds])
  have hab : a.1 = b.1 := by simpa [oneEnds] using hx
  rw [one_normal a, one_normal b, hab]

theorem core_spoke_ends_ne (x : B) (i : Bool) (g : TwistWord) :
    twoEnds (core : TwoArc B) ≠ twoEnds (.spoke x i g) := by
  intro h
  have hx : (Sum.inl x : B ⊕ Bool) ∈ twoEnds (core : TwoArc B) :=
    h.symm ▸ (by simp [twoEnds])
  simpa [twoEnds, core] using hx

theorem windingArc_same_ends (x : B) (i : Bool) (n m : ℤ) :
    twoEnds (windingArc x i n) = twoEnds (windingArc x i m) := rfl

end Endpoints
end Topo.DiskArc
