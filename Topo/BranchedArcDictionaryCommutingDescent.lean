import Topo.AnnularTwistModel

/-! Commutation with the actual deck involution implies fiber preservation.
This provides the reverse direction of the earlier BranchedArcDictionary commutation lemma. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo

def fiberChoice (C : Cover) (b : Sphere) : Space := Classical.choose (C.surjective b)

@[simp] theorem fiberChoice_over (C : Cover) (b : Sphere) : C.p (fiberChoice C b) = b :=
  Classical.choose_spec (C.surjective b)

theorem commuting_respects_fibers (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) {x y : Space} (hxy : C.p x = C.p y) :
    C.p (f x) = C.p (f y) := by
  rcases (C.fibers x y).mp hxy with rfl | rfl
  · rfl
  · rw [hf, deck_over]

theorem commuting_inverse (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) (x : Space) :
    f.symm (C.deck x) = C.deck (f.symm x) := by
  apply f.injective
  rw [Homeomorph.apply_symm_apply, hf, Homeomorph.apply_symm_apply]

def commutingDownMap (C : Cover) (f : Space ≃ₜ Space) : Sphere → Sphere :=
  fun b ↦ C.p (f (fiberChoice C b))

theorem commutingDownMap_over (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) (x : Space) :
    commutingDownMap C f (C.p x) = C.p (f x) :=
  commuting_respects_fibers C f hf (fiberChoice_over C (C.p x))

theorem commutingDownMap_continuous (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) : Continuous (commutingDownMap C f) := by
  apply (C.isOpenMap.isQuotientMap C.p.continuous C.surjective).continuous_iff.mpr
  have he : commutingDownMap C f ∘ C.p = C.p ∘ f := funext (commutingDownMap_over C f hf)
  rw [he]
  exact C.p.continuous.comp f.continuous

def commutingDownstairs (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) : Sphere ≃ₜ Sphere where
  toFun := commutingDownMap C f
  invFun := commutingDownMap C f.symm
  left_inv b := by
    obtain ⟨x, rfl⟩ := C.surjective b
    rw [commutingDownMap_over C f hf,
      commutingDownMap_over C f.symm (commuting_inverse C f hf)]
    simp
  right_inv b := by
    obtain ⟨x, rfl⟩ := C.surjective b
    rw [commutingDownMap_over C f.symm (commuting_inverse C f hf),
      commutingDownMap_over C f hf]
    simp
  continuous_toFun := commutingDownMap_continuous C f hf
  continuous_invFun := commutingDownMap_continuous C f.symm (commuting_inverse C f hf)

theorem commutingDownstairs_marks (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) :
    commutingDownstairs C f hf '' MarkedSphere.marks = MarkedSphere.marks := by
  have hmem (k : Space ≃ₜ Space) (hk : ∀ x, k (C.deck x) = C.deck (k x))
      (b : Sphere) (hb : b ∈ MarkedSphere.marks) :
      commutingDownMap C k b ∈ MarkedSphere.marks := by
    let x := fiberChoice C b
    have hx : C.deck x = x := (C.fixed_iff x).mpr (by simpa [x] using hb)
    apply (C.fixed_iff (k x)).mp
    rw [← hk, hx]
  apply Set.Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    exact hmem f hf b hb
  · intro b hb
    refine ⟨(commutingDownstairs C f hf).symm b,
      hmem f.symm (commuting_inverse C f hf) b hb, Homeomorph.apply_symm_apply _ b⟩

theorem fiberPreserving_of_commutes (C : Cover) (f : Space ≃ₜ Space)
    (hf : ∀ x, f (C.deck x) = C.deck (f x)) : FiberPreserving C f :=
  ⟨commutingDownstairs C f hf, commutingDownstairs_marks C f hf,
    fun x ↦ (commutingDownMap_over C f hf x).symm⟩

theorem fiberPreserving_iff_commutes (C : Cover) (f : Space ≃ₜ Space) :
    FiberPreserving C f ↔ ∀ x, f (C.deck x) = C.deck (f x) :=
  ⟨fun h ↦ h.commutes_deck C f, fiberPreserving_of_commutes C f⟩

end Topo.GenusTwoCoverInputs
