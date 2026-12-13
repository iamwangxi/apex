import Topo.StrongDeformation

/-! # Finite composition of strong deformation retractions -/

noncomputable section
open Topology Convexity ContinuousMap

namespace Topo.Complex.StrongDeformationRetract
universe u
variable {V : Type u} {M L K : Topo.Complex V}

/-- The identity deformation, including complexes with empty realization. -/
def refl (K : Topo.Complex V) :
    StrongDeformationRetract (Set.Subset.refl K.faces) where
  homotopy := Prod.fst
  continuous := continuous_fst
  at_zero _ := rfl
  at_one x := x.2
  fixed _ _ := rfl

variable {hLK : L.faces ⊆ K.faces} {hML : M.faces ⊆ L.faces}
  (D : StrongDeformationRetract hLK) (E : StrongDeformationRetract hML)

/-- The second stage, performed after the first endpoint retraction, remains
relative to the final target. -/
def secondHomotopy :
    ((inclusionMap hLK).comp D.retraction).HomotopyRel
      ((inclusionMap (hML.trans hLK)).comp (E.retraction.comp D.retraction))
      (Set.range (inclusion (hML.trans hLK))) where
  toFun q := inclusion hLK (E.homotopy (D.retraction q.2, q.1))
  continuous_toFun := (continuous_inclusion hLK).comp
    (E.continuous.comp ((D.retraction.continuous.comp continuous_snd).prodMk continuous_fst))
  map_zero_left x := by
    change inclusion hLK (E.homotopy (D.retraction x, 0)) = inclusion hLK (D.retraction x)
    rw [E.at_zero]
  map_one_left _ := rfl
  prop' t x hx := by
    obtain ⟨y, rfl⟩ := hx
    have he : inclusion (hML.trans hLK) y = inclusion hLK (inclusion hML y) := rfl
    rw [he]
    change inclusion hLK (E.homotopy (D.retraction (inclusion hLK (inclusion hML y)), t)) =
      inclusion hLK (D.retraction (inclusion hLK (inclusion hML y)))
    rw [D.retraction_inclusion, E.fixed]

/-- Finite time concatenation, using Mathlib's checked closed-interval pasting. -/
def trans : StrongDeformationRetract (hML.trans hLK) := by
  let H₁ : (ContinuousMap.id K.Realization).HomotopyRel
      ((inclusionMap hLK).comp D.retraction) (Set.range (inclusion (hML.trans hLK))) :=
    { toHomotopy := D.homotopyRel.toHomotopy
      prop' := by
        intro t x hx
        obtain ⟨y, rfl⟩ := hx
        exact D.fixed_of_mem _ (hML y.2) t }
  let H := H₁.trans (D.secondHomotopy E)
  refine
    { homotopy := fun q ↦ H (q.2, q.1)
      continuous := H.continuous.comp continuous_swap
      at_zero := H.map_zero_left
      at_one := ?_
      fixed := ?_ }
  · intro x
    change (H (1, x)).1.weights.support ∈ M.faces
    have he : H (1, x) = inclusion (hML.trans hLK) (E.retraction (D.retraction x)) :=
      H.map_one_left x
    rw [he]
    exact (E.retraction (D.retraction x)).2
  · intro x t
    exact H.prop t _ ⟨x, rfl⟩

/-- Change the ambient complex along equality of its face set. -/
def ambientCongr {K' : Topo.Complex V} (D : StrongDeformationRetract hLK)
    (hKK' : K.faces = K'.faces) :
    StrongDeformationRetract (fun s hs ↦ hKK' ▸ hLK hs) where
  homotopy q := inclusion (fun s hs ↦ hKK' ▸ hs)
    (D.homotopy (inclusion (fun s hs ↦ hKK'.symm ▸ hs) q.1, q.2))
  continuous := (continuous_inclusion _).comp
    (D.continuous.comp ((continuous_inclusion _).comp continuous_fst |>.prodMk continuous_snd))
  at_zero x := by rw [D.at_zero]; rfl
  at_one x := D.at_one _
  fixed x t := by
    change inclusion _ (D.homotopy (inclusion hLK x, t)) = _
    rw [D.fixed]
    rfl

/-- A retract of a contractible ambient space is contractible. -/
theorem target_contractible [ContractibleSpace K.Realization]
    (D : StrongDeformationRetract hLK) : ContractibleSpace L.Realization :=
  D.homotopyEquiv.symm.contractibleSpace

end Topo.Complex.StrongDeformationRetract
