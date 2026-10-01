import Topo.TwoPointArcRecovery
import Topo.TwistClassicalInputs
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! The marked homeomorphism group and its relative isotopy quotient.
All group laws and the passage from equality/inverseness to squares are proved. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere TwistClassical

def markedHomeos (B : Set Space) : Subgroup (Space ≃ₜ Space) where
  carrier := {h | h '' B = B}
  one_mem' := by change id '' B = B; exact Set.image_id B
  mul_mem' := by
    intro f g hf hg
    change (fun x ↦ f (g x)) '' B = B
    calc
      _ = f '' (g '' B) := (Set.image_image f g B).symm
      _ = B := by rw [hg, hf]
  inv_mem' := by
    intro f hf
    exact homeomorph_inv_image f hf

abbrev MarkedHomeo (B : Set Space) := markedHomeos B

theorem relativeIdentity_mul {B : Set Space} {f g : Space ≃ₜ Space}
    (hf : RelativeIdentity B f) (hg : RelativeIdentity B g) : RelativeIdentity B (f * g) := by
  obtain ⟨H, hH⟩ := hf
  obtain ⟨K, hK⟩ := hg
  refine ⟨K.trans H, ?_⟩
  change (K.slice 1).trans (H.slice 1) = f * g
  rw [hH, hK]
  rfl

theorem relativeIdentity_inv {B : Set Space} {f : Space ≃ₜ Space}
    (hf : RelativeIdentity B f) : RelativeIdentity B f⁻¹ := by
  obtain ⟨H, hH⟩ := hf
  exact ⟨H.symm, congrArg Homeomorph.symm hH⟩

def identityHomeos (B : Set Space) : Subgroup (MarkedHomeo B) where
  carrier := {h | RelativeIdentity B h.1}
  one_mem' := by
    refine ⟨AmbientIsotopy.refl B, ?_⟩
    rfl
  mul_mem' := fun hf hg ↦ relativeIdentity_mul hf hg
  inv_mem' := fun hf ↦ relativeIdentity_inv hf

instance identityHomeos_normal (B : Set Space) : (identityHomeos B).Normal where
  conj_mem := by
    intro n hn g
    obtain ⟨H, hH⟩ := hn
    let K := restrictFixed (transportIsotopy g.1 H)
      (show B ⊆ g.1 '' B by rw [g.2])
    refine ⟨K, ?_⟩
    apply Homeomorph.ext
    intro x
    change g.1 (H.slice 1 (g.1.symm x)) = (g.1 * n.1 * g.1⁻¹) x
    rw [hH]
    rfl

abbrev MarkedMappingClass (B : Set Space) := MarkedHomeo B ⧸ identityHomeos B

def mappingClass (B : Set Space) : MarkedHomeo B →* MarkedMappingClass B :=
  QuotientGroup.mk' (identityHomeos B)

theorem mappingClass_one_iff {B : Set Space} (f : MarkedHomeo B) :
    mappingClass B f = 1 ↔ RelativeIdentity B f.1 :=
  QuotientGroup.eq_one_iff f

theorem classes_equal_of_relative {B : Set Space} (f g : MarkedHomeo B)
    (h : RelativeIdentity B (f.1.trans g.1.symm)) :
    mappingClass B f = mappingClass B g := by
  have he : mappingClass B (g⁻¹ * f) = 1 := (mappingClass_one_iff _).mpr h
  rw [map_mul, map_inv] at he
  exact (inv_mul_eq_one.mp he).symm

theorem classes_inverse_of_relative {B : Set Space} (f g : MarkedHomeo B)
    (h : RelativeIdentity B (f.1.trans g.1)) :
    mappingClass B f = (mappingClass B g)⁻¹ := by
  have he : mappingClass B (g * f) = 1 := (mappingClass_one_iff _).mpr h
  rw [map_mul] at he
  exact eq_inv_of_mul_eq_one_right he

/-- Equality or inverseness of half-twist classes gives the corresponding
equality or inverseness of their squares. This step uses only group laws. -/
theorem square_classes_equal_or_inverse {B : Set Space} (f g : MarkedHomeo B)
    (h : RelativeIdentity B (f.1.trans g.1.symm) ∨ RelativeIdentity B (f.1.trans g.1)) :
    mappingClass B (f ^ 2) = mappingClass B (g ^ 2) ∨
      mappingClass B (f ^ 2) = (mappingClass B (g ^ 2))⁻¹ := by
  rcases h with h | h
  · left
    simpa only [map_pow] using congrArg (fun x : MarkedMappingClass B ↦ x ^ 2)
      (classes_equal_of_relative f g h)
  · right
    simp only [map_pow]
    rw [classes_inverse_of_relative f g h]
    exact (inv_pow (mappingClass B g) (2 : ℕ)).symm

end Topo.TwoPointDiskTwist
