import Topo.BranchedArcDictionaryTransport
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Connected

/-! Descent of a fiber-preserving ambient motion, with joint continuity
and pointwise mark fixation derived rather than assumed. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

def downstairs (C : Cover) (f : Space ≃ₜ Space) (hf : FiberPreserving C f) :
    Sphere ≃ₜ Sphere := Classical.choose hf

theorem downstairs_marks (C : Cover) (f : Space ≃ₜ Space) (hf : FiberPreserving C f) :
    downstairs C f hf '' MarkedSphere.marks = MarkedSphere.marks :=
  (Classical.choose_spec hf).1

theorem downstairs_over (C : Cover) (f : Space ≃ₜ Space) (hf : FiberPreserving C f)
    (x : Space) : C.p (f x) = downstairs C f hf (C.p x) :=
  (Classical.choose_spec hf).2 x

theorem downstairs_motion_continuous (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) :
    Continuous (fun q : Sphere × unitInterval ↦ downstairs C (H.slice q.2) (hF q.2) q.1) := by
  have hq : IsOpenQuotientMap C.p := ⟨C.surjective, C.p.continuous, C.isOpenMap⟩
  apply (hq.prodMap (IsOpenQuotientMap.id (X := unitInterval))).isQuotientMap.continuous_iff.mpr
  have he :
      (fun q : Sphere × unitInterval ↦ downstairs C (H.slice q.2) (hF q.2) q.1) ∘
        Prod.map C.p id = fun q : Space × unitInterval ↦ C.p (H.slice q.2 q.1) := by
    funext q
    exact (downstairs_over C (H.slice q.2) (hF q.2) q.1).symm
  rw [he]
  exact C.p.continuous.comp H.continuous

theorem downstairs_at_zero (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) (b : Sphere) :
    downstairs C (H.slice 0) (hF 0) b = b := by
  obtain ⟨x, rfl⟩ := C.surjective b
  rw [← downstairs_over, H.at_zero]

/-- A continuous path in the finite mark set is constant. -/
theorem downstairs_fixes_marks (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) (t : unitInterval)
    (b : Sphere) (hb : b ∈ MarkedSphere.marks) :
    downstairs C (H.slice t) (hF t) b = b := by
  have hmem (s : unitInterval) : downstairs C (H.slice s) (hF s) b ∈ MarkedSphere.marks :=
    Eq.mp (congrArg (fun S : Set Sphere ↦ downstairs C (H.slice s) (hF s) b ∈ S)
      (downstairs_marks C (H.slice s) (hF s))) (Set.mem_image_of_mem _ hb)
  let k : unitInterval → MarkedSphere.marks := fun s ↦ ⟨downstairs C (H.slice s) (hF s) b, hmem s⟩
  have hk : Continuous k :=
    ((downstairs_motion_continuous C H hF).comp
      (continuous_const.prodMk continuous_id)).subtype_mk _
  have : Finite MarkedSphere.marks := MarkedSphere.marks_finite.to_subtype
  have he := TotallyDisconnectedSpace.eq_of_continuous k hk t 0
  exact (congrArg Subtype.val he).trans (downstairs_at_zero C H hF b)

/-- The actual descended ambient isotopy in Convention 2.1. -/
def descendMotion (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) : AmbientIsotopy MarkedSphere.marks where
  slice t := downstairs C (H.slice t) (hF t)
  continuous := downstairs_motion_continuous C H hF
  at_zero := downstairs_at_zero C H hF
  fixed := downstairs_fixes_marks C H hF

theorem descendMotion_over (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) (t : unitInterval) (x : Space) :
    C.p (H.slice t x) = (descendMotion C H hF).slice t (C.p x) :=
  downstairs_over C (H.slice t) (hF t) x

/-- Branch fibers are singletons, so the descended mark fixation forces
pointwise Weierstrass fixation upstairs as well. -/
theorem fiber_motion_fixes_weierstrass (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) (t : unitInterval)
    (x : Space) (hx : x ∈ C.weierstrass) : H.slice t x = x := by
  apply C.fiber_eq_at_branch hx
  rw [descendMotion_over]
  exact downstairs_fixes_marks C H hF t (C.p x) hx

def fiberMotionRelative (C : Cover) (H : Motion Space)
    (hF : ∀ t, FiberPreserving C (H.slice t)) : AmbientIsotopy C.weierstrass where
  slice := H.slice
  continuous := H.continuous
  at_zero := H.at_zero
  fixed := fiber_motion_fixes_weierstrass C H hF

theorem FiberPreserving.commutes_deck (C : Cover) (f : Space ≃ₜ Space)
    (hf : FiberPreserving C f) (x : Space) : f (C.deck x) = C.deck (f x) := by
  obtain ⟨g, hg, hover⟩ := hf
  have he : C.p (f x) = C.p (f (C.deck x)) := by rw [hover, hover, deck_over]
  rcases (C.fibers (f x) (f (C.deck x))).mp he with h | h
  · have hx : C.deck x = x := f.injective h
    have hfx : C.p (f x) ∈ MarkedSphere.marks := by
      rw [hover]
      exact (MarkedSphere.MarkHomeomorph.mem_marks ⟨g, hg⟩ (C.p x)).mpr
        ((C.fixed_iff x).mp hx)
    rw [hx, (C.fixed_iff (f x)).mpr hfx]
  · exact h

/-- A fiber-preserving motion carrying full preimages descends to a relative
six-mark ambient isotopy of the original subsets. -/
theorem isotopic_downstairs_of_fiber_motion (C : Cover)
    (H : Motion Space) (hF : ∀ t, FiberPreserving C (H.slice t))
    {Z W : Set Sphere} (himage : H.slice 1 '' (C.p ⁻¹' Z) = C.p ⁻¹' W) :
    AmbientIsotopic MarkedSphere.marks Z W := by
  refine ⟨descendMotion C H hF, ?_⟩
  have he := image_preimage_of_over C (H.slice 1) ((descendMotion C H hF).slice 1)
    (descendMotion_over C H hF 1) Z
  have hp : C.p ⁻¹' ((descendMotion C H hF).slice 1 '' Z) = C.p ⁻¹' W :=
    he.symm.trans himage
  exact Set.preimage_injective.mpr C.surjective hp

/-- What BH really gives for subsets: it applies once an identity-isotopic,
fiber-preserving endpoint carrying the subsets is already constructed. -/
theorem isotopic_downstairs_of_BH (C : Cover) (hBH : BirmanHilden)
    (f : Space ≃ₜ Space) (hf : FiberPreserving C f) (hi : IsotopicToIdentity f)
    {Z W : Set Sphere} (himage : f '' (C.p ⁻¹' Z) = C.p ⁻¹' W) :
    AmbientIsotopic MarkedSphere.marks Z W := by
  obtain ⟨H, hend, hF⟩ := hBH C f hf hi
  apply isotopic_downstairs_of_fiber_motion C H hF
  rw [hend]
  exact himage

end Topo.GenusTwoCoverInputs
