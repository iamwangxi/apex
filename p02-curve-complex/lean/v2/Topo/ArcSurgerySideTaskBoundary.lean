import Topo.ArcSurgerySideSplit
import Topo.ArcSurgeryBoundaryPLCompletion
import Topo.PLBigonSurgeryTwoArcs

/-! Complete the entire old proper arc to an actual disk boundary.
For loops, use the actual Jordan sides. For nonloops, tame the single arc,
construct a return interval in its complement, and pull that interval back.
The return interval is compact and misses every old interior point, providing
the exact local frontier requested by the frozen specification. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

/-- A genuine return interval for an arbitrary nonloop proper arc.
Single-arc taming is the only ambient motion used. -/
theorem oldArc_return (ht : RelativeTameness) (hA : ArcNonseparation)
    (a : ProperArc) (hne : a.first ≠ a.last) :
    ∃ g : C(unitInterval, Space), Function.Injective g ∧
      a.param 0 = g 0 ∧ a.param 1 = g 1 ∧
      a.carrier ∩ Set.range g = {a.param 0, a.param 1} := by
  obtain ⟨H, hPL⟩ := tame_arc ht a.toArc
  let h := isotopySlice H 1
  let b := a.map h
  have hb : b.first ≠ b.last := hne
  have hbPL : OctahedralPL (Set.range b.param) := by
    change OctahedralPL b.carrier
    rw [show b.carrier = h.1 '' a.carrier from a.map_carrier h]
    exact hPL
  obtain ⟨k, hk, hk0, hk1, hmeet⟩ :=
    ArcSurgeryBoundaryPLCompletion.exists_return_arc hA (b.segment hb).injective hbPL
  let g : C(unitInterval, Space) :=
    ⟨fun t ↦ h.1.symm (k t), h.1.symm.continuous.comp k.continuous⟩
  have hg0 : g 0 = a.param 0 := by
    change h.1.symm (k 0) = a.param 0
    rw [← hk0]
    exact h.1.symm_apply_apply _
  have hg1 : g 1 = a.param 1 := by
    change h.1.symm (k 1) = a.param 1
    rw [← hk1]
    exact h.1.symm_apply_apply _
  refine ⟨g, h.1.symm.injective.comp hk, hg0.symm, hg1.symm, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hxA, t, htx⟩
    have hxB : h.1 x ∈ Set.range b.param := by
      obtain ⟨s, hs⟩ := hxA
      exact ⟨s, congrArg h.1 hs⟩
    have hxK : h.1 x ∈ Set.range k := by
      refine ⟨t, ?_⟩
      rw [← htx]
      exact (h.1.apply_symm_apply _).symm
    have hm := hmeet.subset ⟨hxB, hxK⟩
    rcases hm with hm | hm
    · exact Or.inl (h.1.injective hm)
    · exact Or.inr (h.1.injective hm)
  · rintro x (rfl | rfl)
    · exact ⟨Set.mem_range_self 0, ⟨0, hg0⟩⟩
    · exact ⟨Set.mem_range_self 1, ⟨1, hg1⟩⟩

/-- The complete loop case, without essentiality or any restriction on the
marks contained in the chosen Jordan disk. -/
theorem oldArcBoundary_loop (hJ : JordanSchoenflies) (a : ProperArc)
    (he : a.first = a.last) :
    ∃ E : Set Space, ∃ _P : DiskPatch E, a.carrier ⊆ frontier E ∧
      ∀ x ∈ a.toArc.interior, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, y ∈ frontier E ↔ y ∈ a.carrier := by
  let c := a.circle he
  obtain ⟨J⟩ := hJ ⟨c.param, c.continuous⟩ c.injective
  have hfr : frontier (closure (J.side false)) = a.carrier :=
    (J.frontier_closure_side false).trans c.image
  refine ⟨closure (J.side false), J.diskPatch false, hfr.symm.subset, ?_⟩
  intro x _
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun y _ ↦ by rw [hfr]⟩

/-- A compact return arc supplies both the actual disk and exact boundary
neighbourhoods at all unmarked old points. -/
theorem oldArcBoundary_nonloop (ht : RelativeTameness) (hA : ArcNonseparation)
    (hJ : JordanSchoenflies) (a : ProperArc) (hne : a.first ≠ a.last) :
    ∃ E : Set Space, ∃ _P : DiskPatch E, a.carrier ⊆ frontier E ∧
      ∀ x ∈ a.toArc.interior, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
        ∀ y ∈ U, y ∈ frontier E ↔ y ∈ a.carrier := by
  obtain ⟨g, hg, hg0, hg1, hmeet⟩ := oldArc_return ht hA a hne
  obtain ⟨J⟩ := twoArcs_jordanSides hJ (a.segment hne).injective hg hg0 hg1 hmeet
  have hfr : frontier (closure (J.side false)) = a.carrier ∪ Set.range g :=
    J.frontier_closure_side false
  refine ⟨closure (J.side false), J.diskPatch false,
    fun x hx ↦ hfr.symm ▸ Or.inl hx, ?_⟩
  intro x hx
  have hxG : x ∉ Set.range g := by
    intro hxG
    have hxend := hmeet.subset ⟨hx.1, hxG⟩
    rcases hxend with hxend | hxend
    · exact hx.2 ⟨a.first, a.start.symm.trans hxend.symm⟩
    · exact hx.2 ⟨a.last, a.finish.symm.trans hxend.symm⟩
  have hG : IsClosed (Set.range g) := (g.continuous.isClosedEmbedding hg).isClosed_range
  refine ⟨(Set.range g)ᶜ, hG.isOpen_compl, hxG, ?_⟩
  intro y hy
  rw [hfr]
  exact or_iff_left hy

/-- The frozen C specification, for all proper arcs including loops. Only
the existing single-arc taming, arc nonseparation and Jordan inputs are used. -/
theorem oldArcBoundary_proved (ht : RelativeTameness) (hA : ArcNonseparation)
    (hJ : JordanSchoenflies) : OldArcBoundary := by
  intro a
  by_cases he : a.first = a.last
  · exact oldArcBoundary_loop hJ a he
  · exact oldArcBoundary_nonloop ht hA hJ a he

end Topo.MarkedSphere.ArcSurgerySideSplit
