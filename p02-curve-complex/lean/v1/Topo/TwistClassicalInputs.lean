import Topo.BranchedArcDictionaryCommutingDescent

/-! General classical surface-topology specifications for the twist route.
They are propositions to be supplied, never proof constants. Their literal
truth arguments and precise relation to the sources are in the BranchedArcDictionary report. -/
noncomputable section
open Set Topology

namespace Topo.TwistClassical
open TwistModel SurfaceCurves

structure LocalHalfTurn {X : Type*} [TopologicalSpace X] (τ : X ≃ₜ X) (x : X) where
  domain : Set X
  open_domain : IsOpen domain
  contains : x ∈ domain
  chart : domain ≃ₜ ℂ
  center : chart ⟨x, contains⟩ = 0
  maps : Set.MapsTo τ domain domain
  negation : ∀ y : domain, chart ⟨τ y.1, maps y.2⟩ = -chart y

/-- Equivariant regular-neighborhood theorem for a reflecting circle.
The half-turn local hypothesis rules out a one-sided collar and a
reflection fixed locus through either of the two fixed points. -/
def EquivariantCollar : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X] (τ : X ≃ₜ X),
    (∀ x, τ (τ x) = x) → ∀ (Z : Set X) (w : CircleWitness Z),
    (∀ z, w.param z⁻¹ = τ (w.param z)) →
    (∀ x ∈ Z, τ x = x → Nonempty (LocalHalfTurn τ x)) →
      ∃ N : Collar Z, ∀ u, τ (N.param u) = N.param (flip u)

def IdentityMotion {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) : Prop :=
  ∃ H : Motion X, H.slice 1 = f

/-- Dehn twists depend only on the core isotopy class and handedness.
Both signs are allowed because no oriented collar chart is imposed.
This is the usual regular-neighborhood uniqueness/twist-independence theorem. -/
def TwistComparison : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [ChartedSpace ℂ X]
    (c d : Curve X) (N : Collar c.1) (M : Collar d.1),
    Isotopic c.1 d.1 →
      IdentityMotion (N.globalTwist.trans M.globalTwist.symm) ∨
        IdentityMotion (N.globalTwist.trans M.globalTwist)

/-- A half-twist is specified by its full local model and its support,
not by an arbitrary homeomorphism or an action on endpoint labels. -/
structure HalfTwist (B Z : Set MarkedSphere.Space)
    (f : MarkedSphere.Space ≃ₜ MarkedSphere.Space) where
  chart : QuotientDisk → MarkedSphere.Space
  embedding : IsEmbedding chart
  core_image : chart '' quotientCore = Z
  marks_exact : Set.range chart ∩ B = chart '' quotientBranch
  on_support : ∀ x, f (chart x) = chart (quotientTwist x)
  off_support : ∀ x, x ∉ Set.range chart → f x = x

def RelativeIdentity (B : Set MarkedSphere.Space)
    (f : MarkedSphere.Space ≃ₜ MarkedSphere.Space) : Prop :=
  ∃ H : AmbientIsotopy B, H.slice 1 = f

/-- General half-twist rigidity on any finitely marked sphere with at least
five marks. The standard proof squares the half-twists, applies nonzero
Dehn-twist-power rigidity, and recovers the core arc in the two-mark disk.
There is NO upstairs surface, branched cover, or curve dictionary here. -/
def HalfTwistRigidity : Prop :=
  ∀ (B : Set MarkedSphere.Space), B.Finite → 5 ≤ B.ncard →
    ∀ (Z W : Set MarkedSphere.Space) (f g : MarkedSphere.Space ≃ₜ MarkedSphere.Space),
      Nonempty (HalfTwist B Z f) → Nonempty (HalfTwist B W g) →
      (RelativeIdentity B (f.trans g.symm) ∨ RelativeIdentity B (f.trans g)) →
        AmbientIsotopic B Z W

end Topo.TwistClassical
