import Topo.DiskPatchHomotopy
import Topo.WeakJordanChart

/-! Actual embedded segments in a Jordan patch, and their genuine global
ambient-isotopy classes. The classical inputs are explicit theorem arguments. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry

structure Segment (D : Set Space) (x q : Mark) where
  curve : C(unitInterval, Space)
  injective : Function.Injective curve
  distinct : x ≠ q
  source : curve 0 = mark x
  target : curve 1 = mark q
  contained : ∀ t, curve t ∈ D
  inside : ∀ t, t ≠ 0 → t ≠ 1 → curve t ∈ interior D
  avoids : ∀ t, t ≠ 0 → t ≠ 1 → curve t ∉ marks

variable {D : Set Space} {x q : Mark}

def Segment.witness (a : Segment D x q) : SegmentWitness (Set.range a.curve) where
  first := x
  last := q
  distinct := a.distinct
  param := a.curve
  continuous := a.curve.continuous
  injective := a.injective
  image := rfl
  start := a.source
  finish := a.target
  avoids := a.avoids

def Segment.arc (a : Segment D x q) : MarkedSphere.Arc :=
  ⟨Set.range a.curve, Or.inl ⟨a.witness⟩⟩

def Segment.essentialArc (hC2b : ArcNonseparation) (a : Segment D x q) : EssentialArc :=
  ⟨a.arc, essential_of_nonseparating
    (hC2b a.curve a.injective).isPreconnected⟩

def Segment.vertex (hC2b : ArcNonseparation) (a : Segment D x q) : Vertex :=
  classOf (a.essentialArc hC2b)

@[simp] theorem Segment.ends (hC2b : ArcNonseparation) (a : Segment D x q) :
    (a.vertex hC2b).ends = {x, q} := a.witness.endpoints

def Segment.reverse (a : Segment D x q) : Segment D q x where
  curve := a.curve.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  injective := a.injective.comp unitInterval.symm_bijective.injective
  distinct := a.distinct.symm
  source := by simpa using a.target
  target := by simpa using a.source
  contained t := a.contained _
  inside t h0 h1 := a.inside _ (by simpa using h1) (by simpa using h0)
  avoids t h0 h1 := a.avoids _ (by simpa using h1) (by simpa using h0)

theorem Segment.reverse_range (a : Segment D x q) :
    Set.range a.reverse.curve = Set.range a.curve := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := unitInterval.symm_bijective.surjective t
    exact ⟨s, by change a.curve (unitInterval.symm s) = a.curve t; rw [hs]⟩

theorem Segment.class_eq (hC2b : ArcNonseparation) {p r : Mark}
    {a : Segment D x q} {b : Segment D p r}
    (H : AmbientIsotopic marks (Set.range a.curve) (Set.range b.curve)) :
    a.vertex hC2b = b.vertex hC2b := (classOf_eq_iff _ _).mpr H

@[simp] theorem Segment.reverse_vertex (hC2b : ArcNonseparation) (a : Segment D x q) :
    a.reverse.vertex hC2b = a.vertex hC2b := by
  apply Segment.class_eq hC2b
  rw [a.reverse_range]
  exact AmbientIsotopic.refl _ _

theorem Segment.mixed_class_eq (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (P : DiskPatch D) {a b : Segment D x q}
    (hx : mark x ∈ frontier D) (hq : mark q ∈ interior D)
    (H : SegmentHomotopy a.witness b.witness D) :
    a.vertex hC2b = b.vertex hC2b := by
  apply Segment.class_eq hC2b
  apply localIsotopic_global P.closed
    (by rintro _ ⟨t, rfl⟩; exact a.contained t)
    (by rintro _ ⟨t, rfl⟩; exact b.contained t)
  apply hC4m D _ _ P a.witness b.witness rfl rfl
    (by rintro _ ⟨t, rfl⟩; exact a.contained t)
    (by rintro _ ⟨t, rfl⟩; exact b.contained t) hx hq
  · rintro _ ⟨⟨t, rfl⟩, hm⟩
    exact a.inside t (fun he ↦ hm (by rw [he, a.source]; exact Set.mem_range_self x))
      (fun he ↦ hm (by rw [he, a.target]; exact Set.mem_range_self q))
  · rintro _ ⟨⟨t, rfl⟩, hm⟩
    exact b.inside t (fun he ↦ hm (by rw [he, b.source]; exact Set.mem_range_self x))
      (fun he ↦ hm (by rw [he, b.target]; exact Set.mem_range_self q))
  · exact H

def puncturedToDisk : C(PuncturedDisk, ClosedDisk) :=
  ⟨fun z ↦ ⟨z.1, by simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2⟩,
    continuous_subtype_val.subtype_mk (fun z ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using z.2.2)⟩

/-- Pull back a real segment into any disk coordinates. -/
def Segment.pull (c : Coordinates D) (a : Segment D x q) : C(unitInterval, ClosedDisk) :=
  ⟨fun t ↦ c.equiv.symm ⟨a.curve t, a.contained t⟩,
    c.equiv.symm.continuous.comp (a.curve.continuous.subtype_mk a.contained)⟩

@[simp] theorem Segment.map_pull (c : Coordinates D) (a : Segment D x q)
    (t : unitInterval) : c.map (a.pull c t) = a.curve t :=
  congrArg Subtype.val (c.equiv.apply_symm_apply _)

@[simp] theorem Segment.equiv_pull (c : Coordinates D) (a : Segment D x q)
    (t : unitInterval) : (c.equiv (a.pull c t)).1 = a.curve t :=
  a.map_pull c t

theorem Segment.pull_injective (c : Coordinates D) (a : Segment D x q) :
    Function.Injective (a.pull c) := by
  intro s t he
  apply a.injective
  simpa using congrArg c.map he

theorem Segment.pull_inside (c : Coordinates D) (a : Segment D x q)
    (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : ‖(a.pull c t).1‖ < 1 :=
  (c.inside _).mp (by simpa using a.inside t h0 h1)

theorem Segment.ne_other_mark (a : Segment D x q) {r : Mark}
    (hrx : r ≠ x) (hrq : r ≠ q) (t : unitInterval) : a.curve t ≠ mark r := by
  intro he
  by_cases ht0 : t = 0
  · exact hrx (mark_injective (he.symm.trans (ht0 ▸ a.source)))
  by_cases ht1 : t = 1
  · exact hrq (mark_injective (he.symm.trans (ht1 ▸ a.target)))
  exact a.avoids t ht0 ht1 (he ▸ Set.mem_range_self r)

theorem Segment.all_inside (a : Segment D x q) (hx : mark x ∈ interior D)
    (hq : mark q ∈ interior D) (t : unitInterval) : a.curve t ∈ interior D := by
  by_cases ht0 : t = 0
  · simpa [ht0, a.source] using hx
  by_cases ht1 : t = 1
  · simpa [ht1, a.target] using hq
  exact a.inside t ht0 ht1

/-- C4d is responsible for the ambient-isotopy uniqueness; the homotopy in
the OPEN disk and the global identity extension are project proofs. -/
theorem core_class_unique (hC2b : ArcNonseparation) (hC4d : DiskInteriorEndpointIsotopy)
    (P : DiskPatch D) {p q : Mark} (hp : mark p ∈ interior D)
    (hq : mark q ∈ interior D) (hm : TwoEndpointInteriorMarks D p q)
    (a b : Segment D p q) : a.vertex hC2b = b.vertex hC2b := by
  let c := patchCoordinates P
  let H := linearDiskHomotopy (a.pull c) (b.pull c)
  have hH : SegmentHomotopy a.witness b.witness (interior D) := by
    refine ⟨c.map.comp H, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; simp [H, Segment.witness]
    · intro s; simp [H, Segment.witness]
    · intro t
      have he : a.pull c 0 = b.pull c 0 := c.injective (by simp [a.source, b.source])
      simp [H, linearDiskHomotopy_fixed _ _ he, Segment.witness]
    · intro t
      have he : a.pull c 1 = b.pull c 1 := c.injective (by simp [a.target, b.target])
      simp [H, linearDiskHomotopy_fixed _ _ he, Segment.witness]
    · intro s t
      apply (c.inside _).mpr
      exact linearDiskHomotopy_inside _ _ s t
        ((c.inside _).mp (by simpa using a.all_inside hp hq s))
        ((c.inside _).mp (by simpa using b.all_inside hp hq s))
    · intro s t hz
      have hi : c.map (H (s, t)) ∈ interior D := by
        apply (c.inside _).mpr
        exact linearDiskHomotopy_inside _ _ s t
          ((c.inside _).mp (by simpa using a.all_inside hp hq s))
          ((c.inside _).mp (by simpa using b.all_inside hp hq s))
      exact hz.2 (hm ▸ (show c.map (H (s, t)) ∈ interior D ∩ marks from ⟨hi, hz.1⟩))
  apply Segment.class_eq hC2b
  exact hC4d.global P a.witness b.witness rfl rfl hm
    (by rintro _ ⟨t, rfl⟩; exact a.all_inside hp hq t)
    (by rintro _ ⟨t, rfl⟩; exact b.all_inside hp hq t) hH

end Topo.DiskArc.JordanDiskCharts.Patch
