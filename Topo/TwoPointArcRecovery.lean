import Topo.TwoPointDiskIsotopy
import Topo.SphereBigon

/-! Two-point disk recovery for an arbitrary marking set, for the HR route. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere ClassicalInputs DiskArc.Patch

/-- Embedded intervals without the fixed six-label convention. -/
structure EmbeddedInterval (Z : Set Space) where
  param : C(unitInterval, Space)
  injective : Function.Injective param
  image : Set.range param = Z

theorem EmbeddedInterval.distinct {Z : Set Space} (a : EmbeddedInterval Z) :
    a.param 0 ≠ a.param 1 := by
  intro he
  exact zero_ne_one (congrArg Subtype.val (a.injective he))

def reverseInterval {X : Type*} [TopologicalSpace X] (a : C(unitInterval, X)) :
    C(unitInterval, X) :=
  ⟨fun s ↦ a (unitInterval.symm s), a.continuous.comp unitInterval.continuous_symm⟩

theorem reverseInterval_range {X : Type*} [TopologicalSpace X]
    (a : C(unitInterval, X)) : Set.range (reverseInterval a) = Set.range a := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨unitInterval.symm s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨unitInterval.symm s, by simp [reverseInterval]⟩

/-- Endpoint order is immaterial, but the points themselves remain fixed. -/
theorem disk_arcs_isotopic_unordered
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    (a b : C(unitInterval, Disk)) (ha : Function.Injective a) (hb : Function.Injective b)
    (haI : Set.range a ⊆ diskInside) (hbI : Set.range b ⊆ diskInside)
    (hp : ({a 0, a 1} : Set Disk) = {b 0, b 1}) :
    AmbientIsotopic (diskBoundary ∪ {a 0, a 1}) (Set.range a) (Set.range b) := by
  have hbd : b 0 ≠ b 1 := fun he ↦ zero_ne_one (congrArg Subtype.val (hb he))
  have hmem0 : a 0 = b 0 ∨ a 0 = b 1 := by
    have hm : a 0 ∈ ({a 0, a 1} : Set Disk) := by simp
    simpa only [hp, Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have hmem1 : a 1 = b 0 ∨ a 1 = b 1 := by
    have hm : a 1 ∈ ({a 0, a 1} : Set Disk) := by simp
    simpa only [hp, Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have had : a 0 ≠ a 1 := fun he ↦ zero_ne_one (congrArg Subtype.val (ha he))
  rcases hmem0 with h0 | h0
  · have h1 : a 1 = b 1 := hmem1.resolve_left (fun he ↦ had (h0.trans he.symm))
    exact disk_arcs_isotopic hS hB a b ha hb haI hbI h0 h1
  · have h1 : a 1 = b 0 := hmem1.resolve_right (fun he ↦ had (h0.trans he.symm))
    have hr := disk_arcs_isotopic hS hB a (reverseInterval b) ha
      (hb.comp unitInterval.symm_bijective.injective)
      haI (by rw [reverseInterval_range]; exact hbI)
      (by simpa [reverseInterval] using h0)
      (by simpa [reverseInterval] using h1)
    simpa only [reverseInterval_range] using hr

def pullInterval {D Z : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (ha : Z ⊆ interior D) : C(unitInterval, Disk) :=
  let e := (patchCoordinates P).equiv
  ⟨fun s ↦ e.symm ⟨a.param s, interior_subset (ha (a.image.subset ⟨s, rfl⟩))⟩,
    e.symm.continuous.comp (a.param.continuous.subtype_mk _)⟩

theorem pullInterval_injective {D Z : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (ha : Z ⊆ interior D) :
    Function.Injective (pullInterval P a ha) := by
  intro s t h
  exact a.injective (congrArg Subtype.val ((patchCoordinates P).equiv.symm.injective h))

theorem pullInterval_inside {D Z : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (ha : Z ⊆ interior D) :
    Set.range (pullInterval P a ha) ⊆ diskInside := by
  rintro _ ⟨s, rfl⟩
  apply ((patchCoordinates P).inside _).mp
  simpa [pullInterval] using ha (a.image.subset ⟨s, rfl⟩)

theorem pullInterval_image {D Z : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (ha : Z ⊆ interior D) :
    (patchCoordinates P).equiv '' Set.range (pullInterval P a ha) = {x : D | x.1 ∈ Z} := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    simpa [pullInterval] using a.image.subset (Set.mem_range_self s)
  · intro hx
    obtain ⟨s, hs⟩ := a.image.symm ▸ hx
    refine ⟨pullInterval P a ha s, ⟨s, rfl⟩, ?_⟩
    apply Subtype.ext
    simpa [pullInterval] using hs

/-- The local recovery step for arbitrary finite or infinite marking sets.
Only the exact two-point interior condition is used. -/
theorem two_point_disk_local_recovery
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    {D Z W B : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (b : EmbeddedInterval W)
    (ha : Z ⊆ interior D) (hb : W ⊆ interior D)
    (hM : interior D ∩ B = {a.param 0, a.param 1})
    (hp : ({a.param 0, a.param 1} : Set Space) = {b.param 0, b.param 1}) :
    AmbientIsotopic {x : D | x.1 ∈ B ∪ frontier D}
      {x : D | x.1 ∈ Z} {x : D | x.1 ∈ W} := by
  let c := patchCoordinates P
  let A := pullInterval P a ha
  let C := pullInterval P b hb
  have hA (s) : (c.equiv (A s)).1 = a.param s := by simp [A, c, pullInterval]
  have hC (s) : (c.equiv (C s)).1 = b.param s := by simp [C, c, pullInterval]
  have hpair : ({A 0, A 1} : Set Disk) = {C 0, C 1} := by
    apply Set.image_injective.mpr (Subtype.val_injective.comp c.equiv.injective)
    simpa only [Set.image_pair, Function.comp_apply, hA, hC] using hp
  obtain ⟨H, Himage⟩ := disk_arcs_isotopic_unordered hS hB A C
    (pullInterval_injective P a ha) (pullInterval_injective P b hb)
    (pullInterval_inside P a ha) (pullInterval_inside P b hb) hpair
  have hfixed : {x : D | x.1 ∈ B ∪ frontier D} ⊆
      c.equiv '' (diskBoundary ∪ {A 0, A 1}) := by
    intro x hx
    refine ⟨c.equiv.symm x, ?_, c.equiv.apply_symm_apply x⟩
    rcases hx with hm | hf
    · by_cases hi : x.1 ∈ interior D
      · have hp' : x.1 ∈ ({a.param 0, a.param 1} : Set Space) :=
          hM ▸ (show x.1 ∈ interior D ∩ B from ⟨hi, hm⟩)
        right
        rcases hp' with hp' | hp'
        · left
          apply c.equiv.injective
          apply Subtype.ext
          simpa only [Homeomorph.apply_symm_apply, hA, Set.mem_singleton_iff] using hp'
        · right
          apply c.equiv.injective
          apply Subtype.ext
          simpa only [Homeomorph.apply_symm_apply, hA, Set.mem_singleton_iff] using hp'
      · left
        apply (c.boundary _).mp
        have hf : x.1 ∈ frontier D := by rw [P.closed.frontier_eq]; exact ⟨x.2, hi⟩
        simpa using hf
    · left
      apply (c.boundary _).mp
      simpa using hf
  let K := restrictFixed (transportIsotopy c.equiv H) hfixed
  refine ⟨K, ?_⟩
  rw [← pullInterval_image P a ha, ← pullInterval_image P b hb]
  change (fun x ↦ c.equiv (H.slice 1 (c.equiv.symm x))) ''
    (c.equiv '' Set.range A) = c.equiv '' Set.range C
  rw [Set.image_image]
  simp only [Homeomorph.symm_apply_apply]
  have he : (fun x ↦ c.equiv (H.slice 1 x)) '' Set.range A =
      c.equiv '' (H.slice 1 '' Set.range A) := by rw [Set.image_image]
  rw [he, Himage]

/-- Extend the recovered disk motion by the identity on the sphere. -/
theorem two_point_disk_global_recovery
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    {D Z W B : Set Space} (P : DiskPatch D)
    (a : EmbeddedInterval Z) (b : EmbeddedInterval W)
    (ha : Z ⊆ interior D) (hb : W ⊆ interior D)
    (hM : interior D ∩ B = {a.param 0, a.param 1})
    (hp : ({a.param 0, a.param 1} : Set Space) = {b.param 0, b.param 1}) :
    AmbientIsotopic B Z W := by
  obtain ⟨H, Himage⟩ := two_point_disk_local_recovery hS hB P a b ha hb hM hp
  refine ⟨H.extendByIdentity P.closed, ?_⟩
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    let zD : D := ⟨z, interior_subset (ha hz)⟩
    have hz' : H.slice 1 zD ∈ {y : D | y.1 ∈ W} := Himage ▸ ⟨zD, hz, rfl⟩
    change (H.extendByIdentity P.closed).slice 1 zD.1 ∈ W
    rw [AmbientIsotopy.extendByIdentity_inside]
    exact hz' 
  · intro hx
    let xD : D := ⟨x, interior_subset (hb hx)⟩
    obtain ⟨z, hz, he⟩ := Himage.symm ▸ (show xD ∈ {y : D | y.1 ∈ W} from hx)
    refine ⟨z.1, hz, ?_⟩
    rw [AmbientIsotopy.extendByIdentity_inside]
    exact congrArg Subtype.val he

end Topo.TwoPointDiskTwist
