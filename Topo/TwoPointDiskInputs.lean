import Topo.TwoPointDiskModel

/-!
# The two textbook inputs replacing C4d

These are propositions used as explicit proof parameters.

* Relative disk-arc Schoenflies: a single embedded interval in the open disk
  has standard coordinates extending by the identity on the outer circle.
  This is the planar arc form / relative corollary of Schoenflies; compare
  Epstein, Acta Math. 115 (1966), Appendix A1, pp. 105--106 (the local
  boundary-fixed Schoenflies extension), and Farb--Margalit, A Primer on
  Mapping Class Groups (2012), Sections 1.3.2--1.3.3, pp. 38--41.
  A1 concerns based circles and supplies a local extension tool; it does
  not itself state the whole single-interval normalization. The precise
  planar-arc regular-neighborhood citation and relative outer-boundary
  extension remain source bridges. The output is only a homeomorphism and
  moves the two endpoint labels; no unconditional Lean instance is supplied.

* Generation of Mod(D_2) by the concrete once half twist:
  Farb--Margalit Sections 9.1.1, 9.1.3--9.1.4, pp. 240--245,
  and Section 9.2, pp. 246--247.  We use only surjectivity of the
  integer powers, not uniqueness of the exponent or the whole isomorphism.

Neither statement compares the isotopy classes of two arcs.
-/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist

/-- Unmarked, single-arc relative Schoenflies coordinates. -/
def DiskArcStraightening : Prop :=
  ∀ a : C(unitInterval, Disk), Function.Injective a →
    Set.range a ⊆ diskInside →
    ∃ h : Disk ≃ₜ Disk,
      (∀ z ∈ diskBoundary, h z = z) ∧
      h (a 0) = leftPoint ∧ h (a 1) = rightPoint ∧
      h '' Set.range a = standardArc

/-- The generating part of Mod(D_2) = B_2 = Z, expressed on homeomorphisms.
An isotopy fixes the two points pointwise; a homeomorphism may permute them.
Equality to a power means their difference admits an actual ambient
isotopy from identity, fixing the boundary and both points throughout;
it does not mean mere pointwise fixation or an unspecified component. -/
def TwoStrandBraidGeneration : Prop :=
  ∀ g : Disk ≃ₜ Disk,
    (∀ z ∈ diskBoundary, g z = z) →
    g '' standardPair = standardPair →
    ∃ n : ℤ, ∃ H : AmbientIsotopy fixedSet,
      H.slice 1 = g * halfTwist ^ (-n)

end Topo.TwoPointDiskTwist
