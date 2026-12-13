import Topo.SurfaceCurveClasses

/-! Homeomorphism invariance of the actual curve complex used in the paper. -/
noncomputable section
open Set Topology

namespace Topo.SurfaceCurves.HomeomorphismTransport
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
local instance (priority := 10000) {Z : Type*} [TopologicalSpace Z] :
    DecidableEq (Class Z) := Classical.decEq _

@[simp] theorem symm_image_image (h : X ≃ₜ Y) (Z : Set X) :
    h.symm '' (h '' Z) = Z := h.toEquiv.symm_image_image Z

/-- Conjugation transports an ambient motion, including both continuity conditions. -/
def motion (h : X ≃ₜ Y) (H : Motion X) : Motion Y where
  slice t := (h.symm.trans (H.slice t)).trans h
  continuous := h.continuous.comp
    (H.continuous.comp ((h.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  inverse_continuous := h.continuous.comp
    (H.inverse_continuous.comp ((h.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  at_zero y := by simp [H.at_zero]

theorem isotopic_image (h : X ≃ₜ Y) {Z W : Set X} (H : Isotopic Z W) :
    Isotopic (h '' Z) (h '' W) := by
  obtain ⟨H, hH⟩ := H
  refine ⟨motion h H, ?_⟩
  change (fun y ↦ h (H.slice 1 (h.symm y))) '' (h '' Z) = h '' W
  rw [Set.image_image]
  simp only [Homeomorph.symm_apply_apply, ← Set.image_image, hH]

theorem isotopic_image_iff (h : X ≃ₜ Y) (Z W : Set X) :
    Isotopic (h '' Z) (h '' W) ↔ Isotopic Z W := by
  refine ⟨fun H ↦ ?_, isotopic_image h⟩
  simpa using isotopic_image h.symm H

def circleWitness (h : X ≃ₜ Y) {Z : Set X} (c : CircleWitness Z) :
    CircleWitness (h '' Z) where
  param := h ∘ c.param
  embedding := h.isEmbedding.comp c.embedding
  image := by rw [Set.range_comp, c.image]

theorem boundsDisk_image (h : X ≃ₜ Y) {Z : Set X} (H : BoundsDisk Z) :
    BoundsDisk (h '' Z) := by
  obtain ⟨f, hf, hZ⟩ := H
  exact ⟨h ∘ f, h.isEmbedding.comp hf, by rw [Set.image_comp, hZ]⟩

theorem boundsDisk_image_iff (h : X ≃ₜ Y) (Z : Set X) :
    BoundsDisk (h '' Z) ↔ BoundsDisk Z := by
  refine ⟨fun H ↦ ?_, boundsDisk_image h⟩
  simpa using boundsDisk_image h.symm H

def curve (h : X ≃ₜ Y) (c : Curve X) : Curve Y :=
  ⟨h '' c.1, ⟨c.2.1.map (circleWitness h), fun H ↦ c.2.2 ((boundsDisk_image_iff h c.1).mp H)⟩⟩

@[simp] theorem curve_symm_curve (h : X ≃ₜ Y) (c : Curve X) :
    curve h.symm (curve h c) = c := by
  apply Subtype.ext
  exact h.toEquiv.symm_image_image c.1

/-- All ambient isotopy classes, including the separating classes, are transported. -/
def classMap (h : X ≃ₜ Y) : Class X → Class Y :=
  Quotient.map (curve h) (fun _ _ H ↦ isotopic_image h H)

@[simp] theorem classMap_classOf (h : X ≃ₜ Y) (c : Curve X) :
    classMap h (classOf c) = classOf (curve h c) := rfl

@[simp] theorem classMap_symm_classMap (h : X ≃ₜ Y) (a : Class X) :
    classMap h.symm (classMap h a) = a := by
  induction a using Quotient.inductionOn with
  | h c =>
    change classOf (curve h.symm (curve h c)) = classOf c
    rw [curve_symm_curve]

def classEquiv (h : X ≃ₜ Y) : Class X ≃ Class Y where
  toFun := classMap h
  invFun := classMap h.symm
  left_inv := classMap_symm_classMap h
  right_inv := by intro a; simpa using classMap_symm_classMap h.symm a

theorem separates_image_iff (h : X ≃ₜ Y) (Z : Set X) :
    Separates (h '' Z) ↔ Separates Z := by
  unfold Separates
  rw [← h.image_compl, h.isPreconnected_image]

theorem separating_classMap (h : X ≃ₜ Y) (a : Class X) :
    Separating (classMap h a) ↔ Separating a := by
  induction a using Quotient.inductionOn with
  | h c => exact separates_image_iff h c.1

/-- A crossing chart is carried by restriction of the ambient homeomorphism. -/
theorem crossesAt_image (h : X ≃ₜ Y) {Z W : Set X} {x : X}
    (H : CrossesAt Z W x) : CrossesAt (h '' Z) (h '' W) (h x) := by
  obtain ⟨U, hU, hx, e, he, hZ, hW⟩ := H
  let f := (h.image U).symm.trans e
  refine ⟨h '' U, h.isOpenMap _ hU, ⟨x, hx, rfl⟩, f, ?_, ?_, ?_⟩
  · change e ((h.image U).symm ⟨h x, _⟩) = (0, 0)
    convert he using 1
    congr 1
    apply Subtype.ext
    exact h.symm_apply_apply x
  · intro y
    change y.1 ∈ h '' Z ↔ (e ((h.image U).symm y)).2 = 0
    rw [← hZ ((h.image U).symm y)]
    change y.1 ∈ h '' Z ↔ h.symm y.1 ∈ Z
    constructor
    · rintro ⟨z, hz, he⟩; rw [← he, h.symm_apply_apply]; exact hz
    · intro hy; exact ⟨h.symm y.1, hy, h.apply_symm_apply y.1⟩
  · intro y
    change y.1 ∈ h '' W ↔ (e ((h.image U).symm y)).1 = 0
    rw [← hW ((h.image U).symm y)]
    change y.1 ∈ h '' W ↔ h.symm y.1 ∈ W
    constructor
    · rintro ⟨z, hz, he⟩; rw [← he, h.symm_apply_apply]; exact hz
    · intro hy; exact ⟨h.symm y.1, hy, h.apply_symm_apply y.1⟩

theorem transverse_image (h : X ≃ₜ Y) {Z W : Set X} (H : Transverse Z W) :
    Transverse (h '' Z) (h '' W) := by
  refine ⟨?_, ?_⟩
  · rw [← Set.image_inter h.injective]
    exact H.1.image h
  · intro y hy
    rw [← Set.image_inter h.injective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact crossesAt_image h (H.2 x hx)

theorem intersection_count_image (h : X ≃ₜ Y) (Z W : Set X) :
    ((h '' Z) ∩ (h '' W)).ncard = (Z ∩ W).ncard := by
  rw [← Set.image_inter h.injective]
  exact Set.ncard_image_of_injective _ h.injective

theorem spectrum_image_subset (h : X ≃ₜ Y) (a b : Class X) :
    intersectionSpectrum a b ⊆ intersectionSpectrum (classMap h a) (classMap h b) := by
  rintro n ⟨c, d, hc, hd, ht, hn⟩
  exact ⟨curve h c, curve h d, congrArg (classMap h) hc,
    congrArg (classMap h) hd, transverse_image h ht, by
      simpa only [curve, intersection_count_image] using hn⟩

theorem intersectionSpectrum_classMap (h : X ≃ₜ Y) (a b : Class X) :
    intersectionSpectrum (classMap h a) (classMap h b) = intersectionSpectrum a b := by
  apply Set.Subset.antisymm
  · simpa using spectrum_image_subset h.symm (classMap h a) (classMap h b)
  · exact spectrum_image_subset h a b

/-- This preserves the infimum even when the spectrum is empty, with value infinity. -/
theorem intersection_classMap (h : X ≃ₜ Y) (a b : Class X) :
    intersection (classMap h a) (classMap h b) = intersection a b := by
  unfold intersection
  rw [intersectionSpectrum_classMap]

def complexEquiv (h : X ≃ₜ Y) : Topo.Complex.SimplicialEquiv (C1 X) (C1 Y) where
  toFun := classMap h
  invFun := classMap h.symm
  map_mem := by
    classical
    intro s hs a ha b hb hab
    obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hsb, rfl⟩ := Finset.mem_image.mp hb
    rw [intersection_classMap]
    exact hs a hsa b hsb (fun he ↦ hab (congrArg (classMap h) he))
  inv_mem := by
    classical
    intro s hs a ha b hb hab
    obtain ⟨a, hsa, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hsb, rfl⟩ := Finset.mem_image.mp hb
    rw [intersection_classMap]
    exact hs a hsa b hsb (fun he ↦ hab (congrArg (classMap h.symm) he))
  left_inv := fun a _ ↦ classMap_symm_classMap h a
  right_inv := fun a _ ↦ by simpa using classMap_symm_classMap h.symm a

def realizationHomeomorph (h : X ≃ₜ Y) : (C1 X).Realization ≃ₜ (C1 Y).Realization :=
  (complexEquiv h).realizationHomeomorph

theorem contractible_iff (h : X ≃ₜ Y) :
    ContractibleSpace (C1 X).Realization ↔ ContractibleSpace (C1 Y).Realization :=
  (realizationHomeomorph h).contractibleSpace_iff

end Topo.SurfaceCurves.HomeomorphismTransport
