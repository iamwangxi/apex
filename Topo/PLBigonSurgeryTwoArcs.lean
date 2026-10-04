import Topo.PLBigonSurgeryComplement
import Topo.SphereBigon

/-!
# Two embedded intervals with common endpoints form a Jordan curve

The same statement as `SegmentWitness.union_circle`, but for arbitrary embedded closed
intervals (no marked endpoints).  This is the basic way to feed explicit boundary arcs
(corner discs, collar strips) to the frozen Jordan--Schoenflies input.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- An embedded interval as a path between its endpoints. -/
def arcPath (f : C(unitInterval, Space)) : Path (f 0) (f 1) := ⟨f, rfl, rfl⟩

/-- Go along `f`, then back along `g`. -/
def twoArcLoop (f g : C(unitInterval, Space)) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    Path (f 0) (f 0) :=
  (arcPath f).trans ((arcPath g).cast h0 h1).symm

theorem twoArcLoop_injOn {f g : C(unitInterval, Space)} (hf : Function.Injective f)
    (hg : Function.Injective g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hm : Set.range f ∩ Set.range g = {f 0, f 1}) :
    Set.InjOn (twoArcLoop f g h0 h1).extend (Set.Ico 0 1) := by
  have hpar : ∀ {s t : unitInterval}, f s = g t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t hst
    have hx : f s ∈ Set.range f ∩ Set.range g := ⟨⟨s, rfl⟩, ⟨t, hst.symm⟩⟩
    rw [hm] at hx
    rcases hx with hx | hx
    · have hs : s = 0 := hf hx
      left
      refine ⟨hs, hg ?_⟩
      rw [← hst, hs, h0]
    · have hs : s = 1 := hf hx
      right
      refine ⟨hs, hg ?_⟩
      rw [← hst, hs, h1]
  intro x hx y hy h
  rw [Path.extend_apply (twoArcLoop f g h0 h1) ⟨hx.1, hx.2.le⟩,
    Path.extend_apply (twoArcLoop f g h0 h1) ⟨hy.1, hy.2.le⟩] at h
  simp only [twoArcLoop, arcPath, Path.trans_apply, Path.symm_apply, Path.cast_coe] at h
  split_ifs at h with hxh hyh hyh
  · have he := congrArg Subtype.val (hf h)
    dsimp at he
    linarith
  · have he := hpar h
    rcases he with ⟨he, ht⟩ | ⟨he, ht⟩
    all_goals
      have hs := congrArg Subtype.val he
      have ht' := congrArg Subtype.val ht
      dsimp [unitInterval.symm] at hs ht'
      linarith [hy.2]
  · have he := hpar h.symm
    rcases he with ⟨he, ht⟩ | ⟨he, ht⟩
    all_goals
      have hs := congrArg Subtype.val he
      have ht' := congrArg Subtype.val ht
      dsimp [unitInterval.symm] at hs ht'
      linarith [hx.2]
  · have he := congrArg Subtype.val (hg h)
    dsimp [unitInterval.symm] at he
    linarith

/-- Two embedded intervals meeting exactly in their common endpoints form an embedded circle. -/
theorem exists_circle_of_two_arcs {f g : C(unitInterval, Space)} (hf : Function.Injective f)
    (hg : Function.Injective g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hm : Set.range f ∩ Set.range g = {f 0, f 1}) :
    ∃ c : C(Circle, Space), Function.Injective c ∧ Set.range c = Set.range f ∪ Set.range g := by
  refine ⟨closedPathCircle (twoArcLoop f g h0 h1),
    closedPathCircle_injective _ (twoArcLoop_injOn hf hg h0 h1 hm), ?_⟩
  rw [closedPathCircle_range, twoArcLoop, Path.trans_range, Path.symm_range]
  change Set.range f ∪ Set.range g = _
  rfl

/-- Jordan--Schoenflies for the union of two such arcs. -/
theorem twoArcs_jordanSides (hJ : JordanSchoenflies) {f g : C(unitInterval, Space)}
    (hf : Function.Injective f) (hg : Function.Injective g) (h0 : f 0 = g 0)
    (h1 : f 1 = g 1) (hm : Set.range f ∩ Set.range g = {f 0, f 1}) :
    Nonempty (JordanSides (Set.range f ∪ Set.range g)) := by
  obtain ⟨c, hc, hr⟩ := exists_circle_of_two_arcs hf hg h0 h1 hm
  have h := hJ c hc
  rwa [hr] at h

end Topo.PLBigonSurgery
