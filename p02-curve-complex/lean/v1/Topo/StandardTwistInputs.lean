import Topo.HalfTwistMarkAction

/-!
# Standard twist inputs after removing arc recovery from HR

The two propositions below contain no comparison of arc isotopy classes.

* The local half-twist square normal form: H_alpha^2 = T_boundary(N(alpha)),
  with either sign for an unoriented collar. Its witnesses are a two-mark
  disk certificate and an unmarked boundary twist, not a full general
  regular-neighborhood structure. Source: Farb--Margalit (2012), Section
  9.1.3 and Figure 9.5, and Section 9.3, p. 249. The full quotient certificate
  still requires disk identification, the square-angle calculation, marked
  collar compression and extension outside by identity. This is an explicit
  source-to-interface bridge, not a consequence of mark exchange alone.
  The unit exponent is up to sign; no rigidity conclusion is included.

* Nonzero Dehn-twist-power rigidity for essential curves:
  Farb--Margalit Section 3.3, "Powers of Dehn twists", p. 75.
  We use only equality of unoriented curve classes, not equality of exponents.
  The two complementary sides must each contain at least two marks. Collar
  sign independence and marked ambient-isotopy extension need the standard
  bridges of Sections 3.1 and 1.2.6, Proposition 1.11. The full marked
  mapping-class quotient includes reversing homeomorphisms.

These remain explicit classical proof parameters, not proved instances.
-/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere ClassicalInputs TwistModel TwistClassical

def PuncturedEssentialCircle (B C : Set Space) : Prop :=
  Nonempty (SurfaceCurves.CircleWitness C) ∧ Disjoint C B ∧
    ∃ J : JordanSides C, ∀ s : Bool, 2 ≤ (J.side s ∩ B).ncard

structure BoundaryTwist (B C : Set Space) where
  collar : Collar C
  support_unmarked : Disjoint (Set.range collar.param) B

theorem BoundaryTwist.fixed {B C : Set Space} (T : BoundaryTwist B C) {x : Space}
    (hx : x ∈ B) : T.collar.globalTwist x = x := by
  apply T.collar.globalTwist_outside
  exact fun hs ↦ Set.disjoint_left.mp T.support_unmarked hs hx

def BoundaryTwist.marked {B C : Set Space} (T : BoundaryTwist B C) : MarkedHomeo B :=
  ⟨T.collar.globalTwist, by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [T.fixed hy] using hy
    · intro hx
      exact ⟨x, hx, T.fixed hx⟩⟩

/-- Single-neighborhood geometry and the standard square identity.
No conclusion mentions an isotopy between two arcs. -/
def HalfTwistSquareNormalForm : Prop :=
  ∀ B : Set Space, B.Finite →
    ∀ (Z : Set Space) (f : Space ≃ₜ Space) (H : HalfTwist B Z f),
      ∃ D : TwoPointDisk B Z, ∃ T : BoundaryTwist B D.boundary,
        ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
          mappingClass B (markedHalfTwist H ^ 2) = mappingClass B (T.marked ^ ε)

/-- The usual nonzero-power rigidity, stated only for curves, not arc cores. -/
def NonzeroDehnTwistPowerRigidity : Prop :=
  ∀ B : Set Space, B.Finite →
    ∀ C E : Set Space, PuncturedEssentialCircle B C → PuncturedEssentialCircle B E →
      ∀ (T : BoundaryTwist B C) (U : BoundaryTwist B E) (m n : ℤ),
        m ≠ 0 → n ≠ 0 →
        mappingClass B (T.marked ^ m) = mappingClass B (U.marked ^ n) →
          AmbientIsotopic B C E

end Topo.TwoPointDiskTwist
