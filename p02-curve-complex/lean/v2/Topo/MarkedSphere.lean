import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-! A concrete compact Hausdorff sphere with six distinct labelled points. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere

abbrev Space := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev Mark := Fin 6

def markVector : Mark → EuclideanSpace ℝ (Fin 3) :=
  ![PiLp.single 2 0 1, PiLp.single 2 1 1, PiLp.single 2 2 1,
    PiLp.single 2 0 (-1), PiLp.single 2 1 (-1), PiLp.single 2 2 (-1)]

def mark (i : Mark) : Space := ⟨markVector i, by
  fin_cases i <;> simp [markVector]⟩

theorem mark_injective : Function.Injective mark := by
  intro i j h
  have hv := congrArg Subtype.val h
  change markVector i = markVector j at hv
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hv
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hv
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hv
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | solve | norm_num [markVector, PiLp.single_apply] at h0
    | solve | norm_num [markVector, PiLp.single_apply] at h1
    | solve | norm_num [markVector, PiLp.single_apply] at h2

def marks : Set Space := Set.range mark

theorem marks_finite : marks.Finite := Set.finite_range mark

theorem marks_card : marks.ncard = 6 := by
  rw [marks, Set.ncard_range_of_injective mark_injective]
  simp

end Topo.MarkedSphere

namespace Topo

universe u
variable {X : Type u} [TopologicalSpace X]

/-- An ambient isotopy starting at the identity, fixing `B` pointwise.
Only forward joint continuity is assumed. Each slice includes a continuous inverse. -/
structure AmbientIsotopy (B : Set X) where
  slice : unitInterval → X ≃ₜ X
  continuous : Continuous (fun p : X × unitInterval ↦ slice p.2 p.1)
  at_zero : ∀ x, slice 0 x = x
  fixed : ∀ t x, x ∈ B → slice t x = x

namespace AmbientIsotopy
variable {B : Set X}

def totalEquiv (H : AmbientIsotopy B) : X × unitInterval ≃ X × unitInterval where
  toFun p := (H.slice p.2 p.1, p.2)
  invFun p := ((H.slice p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- Compactness proves the inverse family is jointly continuous; it is not
an additional assumption on isotopies of the sphere. -/
theorem continuous_inverse [CompactSpace X] [T2Space X] (H : AmbientIsotopy B) :
    Continuous (fun p : X × unitInterval ↦ (H.slice p.2).symm p.1) := by
  have hc : Continuous H.totalEquiv := H.continuous.prodMk continuous_snd
  exact continuous_fst.comp hc.continuous_symm_of_equiv_compact_to_t2

def refl (B : Set X) : AmbientIsotopy B where
  slice _ := Homeomorph.refl X
  continuous := continuous_fst
  at_zero _ := rfl
  fixed _ _ _ := rfl

/-- Pointwise composition suffices: both paths start at the identity. -/
def trans (H K : AmbientIsotopy B) : AmbientIsotopy B where
  slice t := (H.slice t).trans (K.slice t)
  continuous := K.continuous.comp (H.continuous.prodMk continuous_snd)
  at_zero x := by simp [H.at_zero, K.at_zero]
  fixed t x hx := by simp [H.fixed t x hx, K.fixed t x hx]

/-- Reverse the ambient motion by taking the inverse of every slice. -/
def symm [CompactSpace X] [T2Space X] (H : AmbientIsotopy B) : AmbientIsotopy B where
  slice t := (H.slice t).symm
  continuous := H.continuous_inverse
  at_zero x := by
    apply (H.slice 0).injective
    rw [Homeomorph.apply_symm_apply, H.at_zero]
  fixed t x hx := (H.slice t).injective (by simp [H.fixed t x hx])

end AmbientIsotopy

/-- Ambient isotopy of unoriented subsets. -/
def AmbientIsotopic (B : Set X) (Z Z' : Set X) : Prop :=
  ∃ H : AmbientIsotopy B, H.slice 1 '' Z = Z'

namespace AmbientIsotopic
variable {B Z Z' Z'' : Set X}

theorem refl (B Z : Set X) : AmbientIsotopic B Z Z := by
  exact ⟨AmbientIsotopy.refl B, Set.image_id Z⟩

theorem symm [CompactSpace X] [T2Space X]
    (h : AmbientIsotopic B Z Z') : AmbientIsotopic B Z' Z := by
  obtain ⟨H, rfl⟩ := h
  refine ⟨H.symm, ?_⟩
  change (H.slice 1).symm '' (H.slice 1 '' Z) = Z
  rw [Set.image_image]
  simp

theorem trans (h : AmbientIsotopic B Z Z') (k : AmbientIsotopic B Z' Z'') :
    AmbientIsotopic B Z Z'' := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨K, hK⟩ := k
  refine ⟨H.trans K, ?_⟩
  change (fun x ↦ K.slice 1 (H.slice 1 x)) '' Z = Z''
  rw [← Set.image_image, hH, hK]

theorem equivalence [CompactSpace X] [T2Space X] (B : Set X) :
    Equivalence (AmbientIsotopic B) :=
  ⟨refl B, fun {_ _} ↦ symm, fun {_ _ _} ↦ trans⟩

end AmbientIsotopic
end Topo
