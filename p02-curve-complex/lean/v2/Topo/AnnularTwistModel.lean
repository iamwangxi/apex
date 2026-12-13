import Topo.BranchedArcDictionaryArcClasses
import Topo.IsotopyExtension
import Mathlib.Topology.Homeomorph.Quotient

/-! An explicit annular twist and its quotient by the half-turn involution.
All maps in this module are constructed, not classical input fields. -/
noncomputable section
open Set Topology

namespace Topo.TwistModel

abbrev Annulus := Circle × unitInterval
def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

@[simp] theorem symm_half : unitInterval.symm half = half := by
  apply Subtype.ext
  norm_num [half, unitInterval.symm]

def flip : Annulus ≃ₜ Annulus where
  toFun x := (x.1⁻¹, unitInterval.symm x.2)
  invFun x := (x.1⁻¹, unitInterval.symm x.2)
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := continuous_fst.inv.prodMk (unitInterval.continuous_symm.comp continuous_snd)
  continuous_invFun := continuous_fst.inv.prodMk (unitInterval.continuous_symm.comp continuous_snd)

@[simp] theorem flip_flip (x : Annulus) : flip (flip x) = x := by simp [flip]

def turn (s : unitInterval) : Circle := Circle.exp (2 * Real.pi * (s : ℝ))

theorem turn_continuous : Continuous turn := by unfold turn; fun_prop

@[simp] theorem turn_zero : turn 0 = 1 := by simp [turn]

@[simp] theorem turn_one : turn 1 = 1 := by
  apply Circle.coe_injective
  simp [turn]

theorem turn_symm (s : unitInterval) : turn (unitInterval.symm s) = (turn s)⁻¹ := by
  unfold turn
  rw [unitInterval.coe_symm_eq]
  have he : 2 * Real.pi * (1 - (s : ℝ)) = 2 * Real.pi + -(2 * Real.pi * (s : ℝ)) := by ring
  rw [he, Circle.exp_add, Circle.exp_neg]
  have h2 : Circle.exp (2 * Real.pi) = 1 := by simp
  rw [h2, one_mul]

def twist : Annulus ≃ₜ Annulus where
  toFun x := (x.1 * turn x.2, x.2)
  invFun x := (x.1 * (turn x.2)⁻¹, x.2)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  continuous_toFun :=
    (continuous_fst.mul (turn_continuous.comp continuous_snd)).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.mul (turn_continuous.comp continuous_snd).inv).prodMk continuous_snd

theorem twist_flip (x : Annulus) : twist (flip x) = flip (twist x) := by
  apply Prod.ext
  · change x.1⁻¹ * turn (unitInterval.symm x.2) = (x.1 * turn x.2)⁻¹
    rw [turn_symm, mul_inv_rev, mul_comm]
  · rfl

def boundary : Set Annulus := {x | x.2 = 0 ∨ x.2 = 1}
def core : Set Annulus := {x | x.2 = half}
def branch : Set Annulus := {(1, half), (-1, half)}

theorem twist_boundary (x : Annulus) (hx : x ∈ boundary) : twist x = x := by
  apply Prod.ext
  · rcases hx with h | h <;> simp [twist, h]
  · rfl

theorem flip_fixed_iff (x : Annulus) : flip x = x ↔ x ∈ branch := by
  constructor
  · intro hx
    have hs := congrArg (fun y : Annulus ↦ (y.2 : ℝ)) hx
    have hh : x.2 = half := by
      apply Subtype.ext
      change 1 - (x.2 : ℝ) = (x.2 : ℝ) at hs
      change (x.2 : ℝ) = 1 / 2
      linarith
    have hz : x.1⁻¹ = x.1 := congrArg Prod.fst hx
    have hc : (x.1 : ℂ) * (x.1 : ℂ) = 1 := by
      have hm : x.1 * x.1 = 1 := by
        have hi := inv_mul_cancel x.1
        rw [hz] at hi
        exact hi
      exact congrArg (fun z : Circle ↦ (z : ℂ)) hm
    rcases mul_self_eq_one_iff.mp hc with h | h
    · exact Or.inl (Prod.ext (Circle.coe_injective h) hh)
    · exact Or.inr (Prod.ext (Circle.coe_injective h) hh)
  · rintro (rfl | rfl) <;> simp [flip, symm_half]

def orbitSetoid : Setoid Annulus where
  r x y := y = x ∨ y = flip x
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    intro x y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (flip_flip x).symm, by
    intro x y z h k
    rcases h with rfl | rfl <;> rcases k with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (flip_flip x)⟩

abbrev QuotientDisk := Quotient orbitSetoid
def q : Annulus → QuotientDisk := Quotient.mk orbitSetoid
instance : CompactSpace QuotientDisk := Quotient.compactSpace

theorem q_continuous : Continuous q := continuous_quotient_mk'
theorem q_surjective : Function.Surjective q := Quotient.mk_surjective
theorem q_eq_iff (x y : Annulus) : q x = q y ↔ y = x ∨ y = flip x := Quotient.eq
@[simp] theorem q_flip (x : Annulus) : q (flip x) = q x :=
  (q_eq_iff x (flip x)).mpr (Or.inr rfl) |>.symm

def quotientTwist : QuotientDisk ≃ₜ QuotientDisk :=
  Homeomorph.Quotient.congr twist (by
    intro x y
    change (y = x ∨ y = flip x) ↔ (twist y = twist x ∨ twist y = flip (twist x))
    rw [← twist_flip, twist.injective.eq_iff, twist.injective.eq_iff])

@[simp] theorem quotientTwist_q (x : Annulus) : quotientTwist (q x) = q (twist x) := rfl

def quotientCore : Set QuotientDisk := q '' core
def quotientBranch : Set QuotientDisk := q '' branch
def quotientBoundary : Set QuotientDisk := q '' boundary

/-- A genuine embedded annular neighborhood; its frontier is specified,
so extending the boundary-fixed twist by the identity is legitimate. -/
structure Collar {X : Type*} [TopologicalSpace X] (Z : Set X) where
  param : Annulus → X
  embedding : IsEmbedding param
  core_image : param '' core = Z
  frontier_image : frontier (Set.range param) = param '' boundary

namespace Collar
variable {X : Type*} [TopologicalSpace X] [T2Space X] {Z : Set X}

theorem closed (N : Collar Z) : IsClosed (Set.range N.param) :=
  (isCompact_range N.embedding.continuous).isClosed

def homeomorph (N : Collar Z) : Annulus ≃ₜ Set.range N.param := N.embedding.toHomeomorph

def localTwist (N : Collar Z) : Set.range N.param ≃ₜ Set.range N.param :=
  (N.homeomorph.symm.trans twist).trans N.homeomorph

omit [T2Space X] in
theorem localTwist_boundary (N : Collar Z) (x : Set.range N.param)
    (hx : x.1 ∈ frontier (Set.range N.param)) : N.localTwist x = x := by
  rw [N.frontier_image] at hx
  obtain ⟨u, hu, he⟩ := hx
  have hxu : N.homeomorph u = x := Subtype.ext he
  rw [← hxu]
  change N.homeomorph (twist (N.homeomorph.symm (N.homeomorph u))) = N.homeomorph u
  rw [Homeomorph.symm_apply_apply, twist_boundary u hu]

def globalTwist (N : Collar Z) : X ≃ₜ X :=
  AmbientIsotopy.extensionHomeomorph N.closed N.localTwist N.localTwist_boundary

theorem globalTwist_param (N : Collar Z) (u : Annulus) :
    N.globalTwist (N.param u) = N.param (twist u) := by
  change AmbientIsotopy.extensionValue N.localTwist (N.homeomorph u).1 = _
  rw [AmbientIsotopy.extensionValue_inside]
  simp only [localTwist, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

theorem globalTwist_outside (N : Collar Z) (x : X) (hx : x ∉ Set.range N.param) :
    N.globalTwist x = x := AmbientIsotopy.extensionValue_outside _ hx

end Collar
end Topo.TwistModel
