import Topo.OpenEdgeCentralChart
import Topo.LoopCircleCoordinates

/-! Uniform interval data at an unmarked point, for segments and based loops. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs

structure InnerParam (Z : Set Space) (x : Space) where
  param : C(unitInterval, Space)
  image : Set.range param = Z
  injective_inner : Set.InjOn param (Set.Ioo (0 : unitInterval) 1)
  center : unitInterval
  center_inner : center ∈ Set.Ioo (0 : unitInterval) 1
  at_center : param center = x
  center_fiber : ∀ t, param t = x → t = center

theorem arc_innerParam (a : Arc) {x : Space} (hx : x ∈ a.interior) :
    Nonempty (InnerParam a.1 x) := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    obtain ⟨t, ht⟩ := w.image.symm ▸ hx.1
    have ht0 : t ≠ 0 := by
      intro he
      exact hx.2 ⟨w.first, w.start.symm.trans (he ▸ ht)⟩
    have ht1 : t ≠ 1 := by
      intro he
      exact hx.2 ⟨w.last, w.finish.symm.trans (he ▸ ht)⟩
    exact ⟨{
      param := ⟨w.param, w.continuous⟩
      image := w.image
      injective_inner := w.injective.injOn
      center := t
      center_inner := ⟨unitInterval.pos_iff_ne_zero.mpr ht0,
        unitInterval.lt_one_iff_ne_one.mpr ht1⟩
      at_center := ht
      center_fiber := fun s hs ↦ w.injective (hs.trans ht.symm) }⟩
  · obtain ⟨w⟩ := hc
    obtain ⟨z, hz⟩ := w.image.symm ▸ hx.1
    have hz1 : z ≠ 1 := by
      intro he
      exact hx.2 ⟨w.base, w.based.symm.trans (he ▸ hz)⟩
    let t := circleSection z
    have ht0 : 0 < t := circleSection_pos hz1
    have ht1 : t < 1 := circleSection_lt_one z
    refine ⟨{
      param := ⟨fun s ↦ w.param (circleCut s), w.continuous.comp circleCut_continuous⟩
      image := ?_
      injective_inner := ?_
      center := t
      center_inner := ⟨ht0, ht1⟩
      at_center := ?_
      center_fiber := ?_ }⟩
    · ext y
      constructor
      · rintro ⟨s, rfl⟩
        exact w.image.le ⟨circleCut s, rfl⟩
      · intro hy
        obtain ⟨v, hv⟩ := w.image.symm ▸ hy
        exact ⟨circleSection v, by simpa using hv⟩
    · intro s hs t ht he
      have hh := congrArg circleSection (w.injective he)
      simpa only [circleSection_cut (ne_of_lt hs.2),
        circleSection_cut (ne_of_lt ht.2)] using hh
    · change w.param (circleCut (circleSection z)) = x
      rw [circleCut_section]
      exact hz
    · intro s hs
      have hh : circleCut s = z := w.injective (hs.trans hz.symm)
      have hs1 : s ≠ 1 := by
        intro he
        subst s
        exact hz1 (by simpa using hh.symm)
      have he := congrArg circleSection hh
      simpa only [circleSection_cut hs1] using he

end Topo.OpenEdgeFlatness
