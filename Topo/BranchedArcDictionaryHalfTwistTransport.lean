import Topo.BranchedArcDictionarySymmetricCollar

/-! Quotient transport of an actual equivariant collar and its twist.
The half-twist certificate is derived from the explicit annular model;
no disk-preimage or curve-dictionary conclusion is assumed. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves TwistModel TwistClassical

def collarQuotientMap (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) : QuotientDisk → Sphere :=
  Quotient.lift (fun u ↦ C.p (N.param u)) (by
    intro u v h
    rcases h with rfl | rfl
    · rfl
    · rw [← hN, deck_over])

@[simp] theorem collarQuotientMap_q (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) (u : Annulus) :
    collarQuotientMap C N hN (q u) = C.p (N.param u) := rfl

theorem collarQuotientMap_continuous (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    Continuous (collarQuotientMap C N hN) :=
  continuous_quot_lift _ (C.p.continuous.comp N.embedding.continuous)

theorem collarQuotientMap_injective (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    Function.Injective (collarQuotientMap C N hN) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro u v he
  apply (q_eq_iff u v).mpr
  rcases (C.fibers (N.param u) (N.param v)).mp he with h | h
  · exact Or.inl (N.embedding.injective h)
  · rw [hN] at h
    exact Or.inr (N.embedding.injective h)

theorem collarQuotientMap_embedding (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    IsEmbedding (collarQuotientMap C N hN) :=
  ((collarQuotientMap_continuous C N hN).isClosedEmbedding
    (collarQuotientMap_injective C N hN)).isEmbedding

theorem collarQuotientMap_saturated (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    C.p ⁻¹' Set.range (collarQuotientMap C N hN) = Set.range N.param := by
  ext x
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := q_surjective v
    rcases (C.fibers (N.param u) x).mp hv with h | h
    · exact ⟨u, h.symm⟩
    · exact ⟨flip u, (hN u).symm.trans h.symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨q u, rfl⟩

theorem collarQuotientMap_core (C : Cover) (a : Set Sphere) (N : Collar (C.p ⁻¹' a))
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    collarQuotientMap C N hN '' quotientCore = a := by
  calc
    collarQuotientMap C N hN '' (q '' core) =
        (collarQuotientMap C N hN ∘ q) '' core := Set.image_image _ _ _
    _ = (C.p ∘ N.param) '' core := rfl
    _ = C.p '' (N.param '' core) := (Set.image_image C.p N.param core).symm
    _ = C.p '' (C.p ⁻¹' a) := congrArg (Set.image C.p) N.core_image
    _ = a := Set.image_preimage_eq a C.surjective

theorem collarQuotientMap_marks (C : Cover) {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    Set.range (collarQuotientMap C N hN) ∩ MarkedSphere.marks =
      collarQuotientMap C N hN '' quotientBranch := by
  ext b
  constructor
  · rintro ⟨⟨v, hv⟩, hb⟩
    obtain ⟨u, rfl⟩ := q_surjective v
    have hx : C.deck (N.param u) = N.param u := (C.fixed_iff _).mpr (by
      change C.p (N.param u) = b at hv
      rw [hv]
      exact hb)
    have hu : flip u = u := N.embedding.injective ((hN u).symm.trans hx)
    exact ⟨q u, ⟨u, (flip_fixed_iff u).mp hu, rfl⟩, hv⟩
  · rintro ⟨v, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨⟨q u, rfl⟩, ?_⟩
    apply (C.fixed_iff _).mp
    rw [hN, (flip_fixed_iff u).mpr hu]

def collarDownTwist (C : Cover) [T2Space Space] {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) : Sphere ≃ₜ Sphere :=
  commutingDownstairs C N.globalTwist (symmetric_twist_commutes C Z N hN)

theorem collarDownTwist_over (C : Cover) [T2Space Space] {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) (x : Space) :
    collarDownTwist C N hN (C.p x) = C.p (N.globalTwist x) :=
  commutingDownMap_over C N.globalTwist (symmetric_twist_commutes C Z N hN) x

theorem collarDownTwist_on_support (C : Cover) [T2Space Space]
    {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) (v : QuotientDisk) :
    collarDownTwist C N hN (collarQuotientMap C N hN v) =
      collarQuotientMap C N hN (quotientTwist v) := by
  refine Quotient.inductionOn v ?_
  intro u
  change collarDownTwist C N hN (collarQuotientMap C N hN (q u)) =
    collarQuotientMap C N hN (quotientTwist (q u))
  rw [quotientTwist_q, collarQuotientMap_q, collarQuotientMap_q,
    collarDownTwist_over, N.globalTwist_param]

theorem collarDownTwist_off_support (C : Cover) [T2Space Space]
    {Z : Set Space} (N : Collar Z)
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u))
    (b : Sphere) (hb : b ∉ Set.range (collarQuotientMap C N hN)) :
    collarDownTwist C N hN b = b := by
  obtain ⟨x, rfl⟩ := C.surjective b
  have hx : x ∉ Set.range N.param := by
    intro h
    apply hb
    have hs : x ∈ C.p ⁻¹' Set.range (collarQuotientMap C N hN) := by
      rw [collarQuotientMap_saturated]
      exact h
    exact hs
  rw [collarDownTwist_over, N.globalTwist_outside _ hx]

/-- Full, explicitly verified half-twist certificate for the descended map. -/
theorem collarDownTwist_halfTwist (C : Cover) [T2Space Space]
    (a : Set Sphere) (N : Collar (C.p ⁻¹' a))
    (hN : ∀ u, C.deck (N.param u) = N.param (flip u)) :
    Nonempty (HalfTwist MarkedSphere.marks a (collarDownTwist C N hN)) :=
  ⟨⟨collarQuotientMap C N hN, collarQuotientMap_embedding C N hN,
    collarQuotientMap_core C a N hN, collarQuotientMap_marks C N hN,
    collarDownTwist_on_support C N hN, collarDownTwist_off_support C N hN⟩⟩

end Topo.GenusTwoCoverInputs
