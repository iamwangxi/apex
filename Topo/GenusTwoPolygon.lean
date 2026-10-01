import Topo.MarkedSphere
import Mathlib.Logic.Relation
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Geometry.Manifold.ChartedSpace

/-! A fixed polygon presentation, not an abstract surface parameter.
The boundary word is a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹.  The geometric
surface certification is an explicitly unproved proposition in GenusTwoClassicalInputs.
-/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

abbrev Disk := Metric.closedBall (0 : ℂ) 1
def diskBoundary : Set Disk := {z | ‖z.1‖ = 1}

def boundaryPoint (z : Circle) : Disk := ⟨(z : ℂ), by
  simp [Metric.mem_closedBall, dist_zero_right]⟩

def edge (k : Fin 8) (t : unitInterval) : Disk :=
  boundaryPoint (Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ)) / 8))

def positiveSide : Fin 4 → Fin 8 := ![0, 1, 4, 5]
def negativeSide : Fin 4 → Fin 8 := ![2, 3, 6, 7]

/-- Only these four orientation-reversing edge identifications generate the quotient. -/
def edgeRelation (x y : Disk) : Prop :=
  ∃ j : Fin 4, ∃ t : unitInterval,
    x = edge (positiveSide j) t ∧ y = edge (negativeSide j) (unitInterval.symm t)

def polygonSetoid : Setoid Disk := Relation.EqvGen.setoid edgeRelation
abbrev Space := Quotient polygonSetoid
def projection : Disk → Space := Quotient.mk polygonSetoid

instance : CompactSpace Disk := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
instance : CompactSpace Space := Quotient.compactSpace

theorem projection_continuous : Continuous projection := continuous_quotient_mk'
theorem projection_surjective : Function.Surjective projection := Quotient.mk_surjective

theorem paired_edges (j : Fin 4) (t : unitInterval) :
    projection (edge (positiveSide j) t) =
      projection (edge (negativeSide j) (unitInterval.symm t)) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, t, rfl, rfl⟩)

theorem edge_on_boundary (k : Fin 8) (t : unitInterval) :
    edge k t ∈ diskBoundary := by
  change ‖(Circle.exp _ : ℂ)‖ = 1
  exact Circle.norm_coe _

theorem cell_euler_characteristic : (1 : ℤ) - 4 + 1 = 2 - 2 * 2 := by norm_num

end Topo.GenusTwo

namespace Topo.SurfaceCurves
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Joint continuity of both directions avoids assuming Hausdorffness of an
as-yet uncertified polygon quotient. For a compact Hausdorff surface the
inverse condition follows from the forward one, as in SixMarkedSphereArcs. -/
structure Motion (X : Type u) [TopologicalSpace X] where
  slice : unitInterval → X ≃ₜ X
  continuous : Continuous (fun p : X × unitInterval ↦ slice p.2 p.1)
  inverse_continuous : Continuous (fun p : X × unitInterval ↦ (slice p.2).symm p.1)
  at_zero : ∀ x, slice 0 x = x

namespace Motion
def refl (X : Type u) [TopologicalSpace X] : Motion X where
  slice _ := Homeomorph.refl X
  continuous := continuous_fst
  inverse_continuous := continuous_fst
  at_zero _ := rfl

def symm (H : Motion X) : Motion X where
  slice t := (H.slice t).symm
  continuous := H.inverse_continuous
  inverse_continuous := H.continuous
  at_zero x := by
    apply (H.slice 0).injective
    rw [Homeomorph.apply_symm_apply, H.at_zero]

def trans (H K : Motion X) : Motion X where
  slice t := (H.slice t).trans (K.slice t)
  continuous := K.continuous.comp (H.continuous.prodMk continuous_snd)
  inverse_continuous := H.inverse_continuous.comp
    (K.inverse_continuous.prodMk continuous_snd)
  at_zero x := by simp [H.at_zero, K.at_zero]
end Motion

def Isotopic (Z W : Set X) : Prop := ∃ H : Motion X, H.slice 1 '' Z = W

namespace Isotopic
theorem refl (Z : Set X) : Isotopic Z Z := ⟨Motion.refl X, Set.image_id Z⟩
theorem symm {Z W : Set X} (h : Isotopic Z W) : Isotopic W Z := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨H.symm, ?_⟩
  change (H.slice 1).symm '' (H.slice 1 '' Z) = Z
  rw [Set.image_image]
  simp
theorem trans {Z W U : Set X} (h : Isotopic Z W) (k : Isotopic W U) :
    Isotopic Z U := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := k
  refine ⟨H.trans K, ?_⟩
  change (fun x ↦ K.slice 1 (H.slice 1 x)) '' Z = U
  rw [← Set.image_image, hH, hK]
end Isotopic

structure CircleWitness (Z : Set X) where
  param : Circle → X
  embedding : IsEmbedding param
  image : Set.range param = Z

def BoundsDisk (Z : Set X) : Prop :=
  ∃ f : Topo.GenusTwo.Disk → X, IsEmbedding f ∧
    f '' Topo.GenusTwo.diskBoundary = Z

/-- Essential means precisely "an embedded circle not bounding an embedded disk". -/
abbrev Curve (X : Type u) [TopologicalSpace X] :=
  {Z : Set X // Nonempty (CircleWitness Z) ∧ ¬ BoundsDisk Z}

def circleSetoid (X : Type u) [TopologicalSpace X] : Setoid (Curve X) where
  r a b := Isotopic a.1 b.1
  iseqv := ⟨fun a ↦ Isotopic.refl a.1, fun h ↦ Isotopic.symm h,
    fun h k ↦ Isotopic.trans h k⟩

abbrev Class (X : Type u) [TopologicalSpace X] := Quotient (circleSetoid X)
def classOf (a : Curve X) : Class X := Quotient.mk (circleSetoid X) a

theorem classOf_eq_iff (a b : Curve X) :
    classOf a = classOf b ↔ Isotopic a.1 b.1 := Quotient.eq

def Separates (Z : Set X) : Prop := ¬ IsPreconnected Zᶜ

theorem separates_image (h : X ≃ₜ X) (Z : Set X) :
    Separates (h '' Z) ↔ Separates Z := by
  unfold Separates
  rw [← h.image_compl, h.isPreconnected_image]

def Separating : Class X → Prop :=
  Quotient.lift (fun a : Curve X ↦ Separates a.1) (by
    intro a b hab
    obtain ⟨H, hH⟩ := hab
    exact propext (hH ▸ (separates_image (H.slice 1) a.1).symm))

@[simp] theorem separating_classOf (a : Curve X) :
    Separating (classOf a) ↔ Separates a.1 := Iff.rfl

theorem exists_representative (a : Class X) : ∃ c : Curve X, classOf c = a :=
  Quotient.mk_surjective a

end Topo.SurfaceCurves
