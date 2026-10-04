import Topo.TwoPointDiskInputs

/-! The kernel-checked stabilizer correction and transport to C4d. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist

universe u v

def transportIsotopy {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} (e : X ≃ₜ Y) (H : AmbientIsotopy B) :
    AmbientIsotopy (e '' B) where
  slice t := (e.symm.trans (H.slice t)).trans e
  continuous := e.continuous.comp
    (H.continuous.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  at_zero y := by simp [H.at_zero]
  fixed t y hy := by
    obtain ⟨x, hx, rfl⟩ := hy
    simp [H.fixed t x hx]

def restrictFixed {X : Type u} [TopologicalSpace X] {B C : Set X}
    (H : AmbientIsotopy B) (h : C ⊆ B) : AmbientIsotopy C where
  slice := H.slice
  continuous := H.continuous
  at_zero := H.at_zero
  fixed t x hx := H.fixed t x (h hx)

theorem symm_fixed {X : Type u} [TopologicalSpace X]
    (h : X ≃ₜ X) {B : Set X} (hf : ∀ z ∈ B, h z = z) :
    ∀ z ∈ B, h.symm z = z := by
  intro z hz
  apply h.injective
  simp [hf z hz]

/-- All embedded interior intervals with the same endpoints are isotopic
in the two-point disk. There is deliberately no path homotopy assumption. -/
theorem disk_arcs_isotopic
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    (a b : C(unitInterval, Disk)) (ha : Function.Injective a) (hb : Function.Injective b)
    (haI : Set.range a ⊆ diskInside) (hbI : Set.range b ⊆ diskInside)
    (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    AmbientIsotopic (diskBoundary ∪ {a 0, a 1}) (Set.range a) (Set.range b) := by
  obtain ⟨A, Af, A0, A1, Ai⟩ := hS a ha haI
  obtain ⟨B, Bf, B0, B1, Bi⟩ := hS b hb hbI
  let g : Disk ≃ₜ Disk := B.symm.trans A
  have gf : ∀ z ∈ diskBoundary, g z = z := by
    intro z hz
    simp [g, symm_fixed B Bf z hz, Af z hz]
  have g0 : g leftPoint = leftPoint := by
    change A (B.symm leftPoint) = leftPoint
    have he : B.symm leftPoint = b 0 := by rw [← B0]; simp
    rw [he, ← h0, A0]
  have g1 : g rightPoint = rightPoint := by
    change A (B.symm rightPoint) = rightPoint
    have he : B.symm rightPoint = b 1 := by rw [← B1]; simp
    rw [he, ← h1, A1]
  have gp : g '' standardPair = standardPair := by
    simp [standardPair, g0, g1]
  obtain ⟨n, H, H1⟩ := hB g gf gp
  have hf : diskBoundary ∪ {a 0, a 1} ⊆ A.symm '' fixedSet := by
    intro z hz
    refine ⟨A z, ?_, A.symm_apply_apply z⟩
    rcases hz with hz | hz
    · exact Or.inl (by simpa only [Af z hz] using hz)
    · rcases hz with rfl | rfl
      · exact Or.inr (by simp [standardPair, A0])
      · exact Or.inr (by simp [standardPair, A1])
  let K := restrictFixed (transportIsotopy A.symm H) hf
  refine ⟨K, ?_⟩
  change (fun z ↦ A.symm (H.slice 1 (A z))) '' Set.range a = Set.range b
  have hi : (fun z ↦ A.symm (H.slice 1 (A z))) '' Set.range a =
      A.symm '' (H.slice 1 '' (A '' Set.range a)) := by
    rw [Set.image_image, Set.image_image]
  have hi2 : (g * halfTwist ^ (-n)) '' standardArc = g '' standardArc := by
    calc
      (g * halfTwist ^ (-n)) '' standardArc =
          g '' ((halfTwist ^ (-n)) '' standardArc) := by rw [Set.image_image]; rfl
      _ = g '' standardArc := by rw [halfTwist_zpow_standardArc]
  rw [hi, Ai, H1, hi2, Set.image_image]
  simp only [g, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rw [← Bi, Set.image_image]
  simp

open MarkedSphere ClassicalInputs DiskArc.Patch

/-- Lift a sphere interval into the disk coordinates, retaining its whole
closed image. No tameness or homotopy conclusion is used in this conversion. -/
def diskParam {D Z : Set Space} (P : DiskPatch D) (a : SegmentWitness Z)
    (ha : Z ⊆ interior D) : C(unitInterval, Disk) :=
  let e := (patchCoordinates P).equiv
  ⟨fun s ↦ e.symm ⟨a.param s, interior_subset (ha (a.image.subset ⟨s, rfl⟩))⟩,
    e.symm.continuous.comp (a.continuous.subtype_mk _)⟩

theorem diskParam_injective {D Z : Set Space} (P : DiskPatch D)
    (a : SegmentWitness Z) (ha : Z ⊆ interior D) :
    Function.Injective (diskParam P a ha) := by
  intro s t h
  exact a.injective (congrArg Subtype.val ((patchCoordinates P).equiv.symm.injective h))

theorem diskParam_inside {D Z : Set Space} (P : DiskPatch D)
    (a : SegmentWitness Z) (ha : Z ⊆ interior D) :
    Set.range (diskParam P a ha) ⊆ diskInside := by
  rintro _ ⟨s, rfl⟩
  apply ((patchCoordinates P).inside _).mp
  simpa [diskParam] using ha (a.image.subset ⟨s, rfl⟩)

theorem diskParam_image {D Z : Set Space} (P : DiskPatch D)
    (a : SegmentWitness Z) (ha : Z ⊆ interior D) :
    (patchCoordinates P).equiv '' Set.range (diskParam P a ha) = {x : D | x.1 ∈ Z} := by
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    simpa [diskParam] using a.image.subset (Set.mem_range_self s)
  · intro hx
    obtain ⟨s, hs⟩ := a.image.symm ▸ hx
    refine ⟨diskParam P a ha s, ⟨s, rfl⟩, ?_⟩
    apply Subtype.ext
    simpa [diskParam] using hs

/-- The stronger C4d result: two endpoint marks suffice, without any homotopy. -/
theorem local_two_endpoint_arcs_isotopic
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    (D Z Z' : Set Space) (P : DiskPatch D)
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (h0 : a.first = b.first) (h1 : a.last = b.last)
    (hM : TwoEndpointInteriorMarks D a.first a.last)
    (ha : Z ⊆ interior D) (hb : Z' ⊆ interior D) :
    LocalIsotopic D Z Z' := by
  let c := patchCoordinates P
  let A := diskParam P a ha
  let B := diskParam P b hb
  have hA0 : (c.equiv (A 0)).1 = mark a.first := by simp [A, c, diskParam, a.start]
  have hA1 : (c.equiv (A 1)).1 = mark a.last := by simp [A, c, diskParam, a.finish]
  have he0 : A 0 = B 0 := by
    apply c.equiv.injective
    apply Subtype.ext
    simp [A, B, c, diskParam, a.start, b.start, h0]
  have he1 : A 1 = B 1 := by
    apply c.equiv.injective
    apply Subtype.ext
    simp [A, B, c, diskParam, a.finish, b.finish, h1]
  obtain ⟨H, Himage⟩ := disk_arcs_isotopic hS hB A B
    (diskParam_injective P a ha) (diskParam_injective P b hb)
    (diskParam_inside P a ha) (diskParam_inside P b hb) he0 he1
  have hfixed : {x : D | x.1 ∈ marks ∪ frontier D} ⊆
      c.equiv '' (diskBoundary ∪ {A 0, A 1}) := by
    intro x hx
    refine ⟨c.equiv.symm x, ?_, c.equiv.apply_symm_apply x⟩
    rcases hx with hm | hf
    · by_cases hi : x.1 ∈ interior D
      · have hp : x.1 ∈ ({mark a.first, mark a.last} : Set Space) :=
          hM ▸ (show x.1 ∈ interior D ∩ marks from ⟨hi, hm⟩)
        right
        rcases hp with hp | hp
        · left
          apply c.equiv.injective
          apply Subtype.ext
          simpa [hA0] using hp
        · right
          apply c.equiv.injective
          apply Subtype.ext
          simpa [hA1] using hp
      · left
        apply (c.boundary _).mp
        have hf : x.1 ∈ frontier D := by
          rw [P.closed.frontier_eq]
          exact ⟨x.2, hi⟩
        simpa using hf
    · left
      apply (c.boundary _).mp
      simpa using hf
  let K := restrictFixed (transportIsotopy c.equiv H) hfixed
  refine ⟨K, ?_⟩
  rw [← diskParam_image P a ha, ← diskParam_image P b hb]
  change (fun x ↦ c.equiv (H.slice 1 (c.equiv.symm x))) ''
    (c.equiv '' Set.range A) = c.equiv '' Set.range B
  rw [Set.image_image]
  simp only [Homeomorph.symm_apply_apply]
  rw [← Set.image_image, Himage]

/-- C4d derived from two textbook inputs. Its path-homotopy premise is unused. -/
theorem diskInteriorEndpointIsotopy_of_schoenflies_braid
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration) :
    DiskInteriorEndpointIsotopy := by
  intro D Z Z' P a b h0 h1 hM ha hb _
  exact local_two_endpoint_arcs_isotopic hS hB D Z Z' P a b h0 h1 hM ha hb

end Topo.TwoPointDiskTwist
