import Topo.BasedLoopIsotopySplit

/-! Relative paths on the sphere with only the loop base point filled in,
and their descent to the corrected C4l based-circle interface. -/

noncomputable section
open Set Topology

namespace Topo.LoopPaths
open MarkedSphere ClassicalInputs

abbrev FilledSphere (p : Mark) := {x : Space // x ∉ marks \ {mark p}}

def filledBase (p : Mark) : FilledSphere p := ⟨mark p, by simp⟩

def circleFilled {Z : Set Space} (w : CircleWitness Z) (p : Mark) (hp : w.base = p) :
    C(Circle, FilledSphere p) :=
  ⟨fun z ↦ ⟨w.param z, by
      intro h
      by_cases hz : z = 1
      · subst z
        exact h.2 (by simp [w.based, hp])
      · exact w.avoids z hz h.1⟩,
    w.continuous.subtype_mk _⟩

def cutCircle {Z : Set Space} (w : CircleWitness Z) (p : Mark) (hp : w.base = p) :
    Path (filledBase p) (filledBase p) where
  toFun s := circleFilled w p hp (circleCut s)
  continuous_toFun := (circleFilled w p hp).continuous.comp circleCut_continuous
  source' := by apply Subtype.ext; simp [circleFilled, filledBase, w.based, hp]
  target' := by apply Subtype.ext; simp [circleFilled, filledBase, w.based, hp]

theorem cutCircle_reverse {Z : Set Space} (w : CircleWitness Z) (p : Mark) (hp : w.base = p) :
    cutCircle w.reverse p hp = (cutCircle w p hp).symm := by
  apply Path.ext
  funext s
  apply Subtype.ext
  change w.param ((circleCut s)⁻¹) = w.param (circleCut (unitInterval.symm s))
  rw [circleCut_symm]

theorem based_homotopy_of_paths {Z Z' : Set Space}
    (a : CircleWitness Z) (b : CircleWitness Z') (p : Mark)
    (ha : a.base = p) (hb : b.base = p)
    (h : (cutCircle a p ha).Homotopic (cutCircle b p hb)) :
    BasedCircleHomotopy a b Set.univ := by
  obtain ⟨H⟩ := h
  let F : C(unitInterval × unitInterval, Space) :=
    ⟨fun st ↦ (H (st.2, st.1)).1,
      continuous_subtype_val.comp (H.continuous.comp continuous_swap)⟩
  let W : LoopRectangle Z Z' Set.univ := {
    left := a
    right := b
    same_base := ha.trans hb.symm
    filling := F
    source := fun s ↦ by
      have hs := congrArg Subtype.val (H.map_zero_left s)
      exact hs
    target := fun s ↦ by
      have hs := congrArg Subtype.val (H.map_one_left s)
      exact hs
    left_fixed := fun t ↦ by
      have hs := congrArg Subtype.val (Path.Homotopy.source H t)
      simpa only [F, ContinuousMap.coe_mk, filledBase, ha] using hs
    right_fixed := fun t ↦ by
      have hs := congrArg Subtype.val (Path.Homotopy.target H t)
      simpa only [F, ContinuousMap.coe_mk, filledBase, ha] using hs
    range_closed := fun _ _ ↦ by simp }
  refine ⟨⟨W.descended, W.descended_continuous⟩, ?_, ?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_⟩
  · intro z
    change W.filling (circleSection z, 0) = a.param z
    rw [W.source, circleCut_section]
  · intro z
    change W.filling (circleSection z, 1) = b.param z
    rw [W.target, circleCut_section]
  · intro t
    change W.filling (circleSection 1, t) = a.param 1
    rw [circleSection_one, W.left_fixed, a.based]
  · intro z t
    have hm := (H (t, circleSection z)).2
    simpa only [W, LoopRectangle.descended, F, ContinuousMap.coe_mk, ha] using hm

end Topo.LoopPaths
