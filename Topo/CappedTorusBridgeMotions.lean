import Topo.CappedTorusBridgeRetraction

/-! Generic constructors of `Motion`: conjugation by a homeomorphism, a path of
translations in a topological additive group, and a motion obtained from a jointly
continuous family of bijections of a compact Hausdorff space. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves

universe u v

section Conj
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugate a motion of `X` by a homeomorphism `X ≃ₜ Y`. -/
def Motion.conj (e : X ≃ₜ Y) (H : Motion X) : Motion Y where
  slice t := e.symm.trans ((H.slice t).trans e)
  continuous := by
    have h1 : Continuous (fun p : Y × unitInterval ↦ (e.symm p.1, p.2)) :=
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
    exact e.continuous.comp (H.continuous.comp h1)
  inverse_continuous := by
    have h1 : Continuous (fun p : Y × unitInterval ↦ (e.symm p.1, p.2)) :=
      (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
    exact e.continuous.comp (H.inverse_continuous.comp h1)
  at_zero y := by
    simp [H.at_zero]

end Conj

section Translation
variable {G : Type u} [TopologicalSpace G] [AddGroup G] [IsTopologicalAddGroup G]

/-- A path of translations starting at the identity. -/
def translationMotion (γ : unitInterval → G) (hγ : Continuous γ) (h0 : γ 0 = 0) :
    Motion G where
  slice t := Homeomorph.addRight (γ t)
  continuous := continuous_fst.add (hγ.comp continuous_snd)
  inverse_continuous := continuous_fst.add (hγ.comp continuous_snd).neg
  at_zero x := by simp [h0]

theorem translationMotion_slice (γ : unitInterval → G) (hγ : Continuous γ) (h0 : γ 0 = 0)
    (t : unitInterval) (x : G) : (translationMotion γ hγ h0).slice t x = x + γ t := rfl

end Translation

section Compact
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- A jointly continuous family of bijections of a compact Hausdorff space, starting at
the identity, is a motion; the inverse family is automatically jointly continuous. -/
def motionOfCompact (f : unitInterval → X → X)
    (hf : Continuous (fun p : X × unitInterval ↦ f p.2 p.1))
    (hb : ∀ t, Function.Bijective (f t)) (h0 : ∀ x, f 0 x = x) : Motion X where
  slice t := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (f t) (hb t))
    (hf.comp (continuous_id.prodMk continuous_const))
  continuous := hf
  inverse_continuous := by
    let F : X × unitInterval ≃ X × unitInterval :=
      { toFun := fun p ↦ (f p.2 p.1, p.2)
        invFun := fun q ↦ ((Equiv.ofBijective (f q.2) (hb q.2)).symm q.1, q.2)
        left_inv := fun p ↦ by
          simp only [Equiv.ofBijective_symm_apply_apply]
        right_inv := fun q ↦ by
          simp only [Equiv.ofBijective_apply_symm_apply] }
    have hF : Continuous F := hf.prodMk continuous_snd
    have hG : Continuous F.symm := (Continuous.homeoOfEquivCompactToT2 hF).symm.continuous
    exact continuous_fst.comp hG
  at_zero x := h0 x

theorem motionOfCompact_slice (f : unitInterval → X → X)
    (hf : Continuous (fun p : X × unitInterval ↦ f p.2 p.1))
    (hb : ∀ t, Function.Bijective (f t)) (h0 : ∀ x, f 0 x = x) (t : unitInterval) (x : X) :
    (motionOfCompact f hf hb h0).slice t x = f t x := rfl

end Compact

end Topo.CappedTorusBridge
