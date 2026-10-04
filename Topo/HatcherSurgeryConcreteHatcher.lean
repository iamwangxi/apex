import Topo.HatcherSurgeryConcreteCut
import Topo.OneMarkedJordanDisk

/-! Identify the concrete candidate with its actual first-cut branch using
the existing mixed-endpoint disk theorem. No surgery or rank input is added. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Concrete
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
open Topo.RealRibbon.Examples

structure CapEnvelope where
  disk : Set Space
  patch : DiskPatch disk
  contains : closure positiveSide \ {mark 0} ⊆ interior disk
  boundary_base : mark 0 ∈ frontier disk
  inside_marks : interior disk ∩ marks = {mark 1}

theorem exists_capEnvelope (hJ : JordanSchoenflies) (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) : Nonempty CapEnvelope := by
  obtain ⟨J⟩ := hJ ⟨loopParam, loopParam_continuous⟩ loopParam_injective
  obtain ⟨bp, bn, hne, hp, hn⟩ := jordan_signs J
  let a := ProperArc.ofCircle loopWitness
  have ha : a.carrier = loopArc.1 := ProperArc.ofCircle_carrier loopWitness
  obtain ⟨b, ⟨K⟩, hbi, _⟩ := exists_adaptive_boundary_push (J.legal_diskPatch bn) a
    (by rw [J.legal_closedSide_frontier]; exact ha.le) marks_finite.isClosed
    Set.Subset.rfl (Set.disjoint_left.mpr (fun _ hx hm ↦ hx.2 hm))
  have hi := ambient_of_properlyHomotopic ci cl (ha.symm ▸ loop_essential hJ)
    ⟨a, b, rfl, rfl, ⟨K⟩⟩
  obtain ⟨H, hH⟩ := hi
  let h := isotopySlice H 1
  let A := h.1 '' J.side bp
  let B := h.1 '' J.side bn
  let E := h.1 '' closure (J.side bp)
  let P := Topo.BigonTransport.mapDiskPatch (J.legal_diskPatch bp) h.1
  have hA : A = interior E := by
    dsimp [A, E]
    rw [← h.1.image_interior, J.legal_closedSide_interior]
  have hAB : Disjoint A B := Set.disjoint_image_of_injective h.1.injective (by
    cases bp <;> cases bn <;> first | exact J.disjoint | exact J.disjoint.symm | simp at hne)
  have hAo : IsOpen A := h.1.isOpenMap _ (J.open_side bp)
  have hBo : IsOpen B := h.1.isOpenMap _ (J.open_side bn)
  have hCover : A ∪ B = b.carrierᶜ := by
    dsimp [A, B]
    rw [← Set.image_union]
    have hcover : J.side bp ∪ J.side bn = a.carrierᶜ := by
      rw [hp, hn, ha]
      exact sign_sides_cover
    rw [hcover, h.1.image_compl]
    exact congrArg Set.compl hH
  have b0 : b.param 0 = mark 0 := b.start.trans (congrArg mark K.first_eq.symm)
  have b1 : b.param 1 = mark 0 := b.finish.trans (congrArg mark K.last_eq.symm)
  have bInside : ∀ s, s ≠ 0 → s ≠ 1 → b.param s ∈ negativeSide := by
    intro s hs0 hs1
    have hs := hbi ⟨Set.mem_range_self s, b.avoids s hs0 hs1⟩
    rw [J.legal_closedSide_interior, hn] at hs
    exact hs
  have hPositiveMiss : Disjoint positiveSide b.carrier := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨s, rfl⟩
    by_cases hs0 : s = 0
    · rw [hs0, b0] at hx
      exact (by norm_num [positiveSide, height, mark, markVector, PiLp.single_apply] at hx)
    by_cases hs1 : s = 1
    · rw [hs1, b1] at hx
      exact (by norm_num [positiveSide, height, mark, markVector, PiLp.single_apply] at hx)
    exact Set.disjoint_left.mp sign_sides_disjoint hx (bInside s hs0 hs1)
  have hm1A : mark 1 ∈ A := ⟨mark 1, hp.symm ▸ ((mark_positive 1).mpr rfl), h.2 1⟩
  have hPosA : positiveSide ⊆ A := by
    have hc : positiveSide ⊆ A ∪ B := by
      rw [hCover]
      exact fun x hx hm ↦ Set.disjoint_left.mp hPositiveMiss hx hm
    rcases (sign_sides_connected hJ).1.isPreconnected.subset_or_subset hAo hBo hAB hc
      with hs | hs
    · exact hs
    · exact False.elim (Set.disjoint_left.mp hAB hm1A (hs ((mark_positive 1).mpr rfl)))
  have hClB : closure positiveSide ⊆ Bᶜ := closure_minimal
    (fun x hx hxb ↦ Set.disjoint_left.mp hAB (hPosA hx) hxb) hBo.isClosed_compl
  have hClNeg : closure positiveSide ⊆ negativeSideᶜ := closure_minimal
    (fun x hx hxn ↦ Set.disjoint_left.mp sign_sides_disjoint hx hxn)
    sign_sides_open.2.isClosed_compl
  have hClMiss : ∀ x ∈ closure positiveSide, x ≠ mark 0 → x ∉ b.carrier := by
    intro x hx hx0 hxb
    obtain ⟨s, hs⟩ := hxb
    by_cases hs0 : s = 0
    · exact hx0 (hs.symm.trans (hs0 ▸ b0))
    by_cases hs1 : s = 1
    · exact hx0 (hs.symm.trans (hs1 ▸ b1))
    exact hClNeg hx (hs ▸ bInside s hs0 hs1)
  have hContains : closure positiveSide \ {mark 0} ⊆ interior E := by
    rintro x ⟨hx, hx0⟩
    have hc : x ∈ A ∪ B := hCover.symm ▸ hClMiss x hx hx0
    rw [← hA]
    exact hc.resolve_right (hClB hx)
  have hbase : mark 0 ∈ frontier E := by
    dsimp [E]
    rw [← h.1.image_frontier, J.legal_closedSide_frontier]
    exact ⟨mark 0, ⟨1, loopParam_one⟩, h.2 0⟩
  have hMarks : interior E ∩ marks = {mark 1} := by
    rw [← hA]
    apply Set.Subset.antisymm
    · rintro x ⟨⟨y, hy, hyx⟩, i, hix⟩
      have he : y = mark i := h.1.injective (hyx.trans (hix.symm.trans (h.2 i).symm))
      rw [he, hp] at hy
      have hi := (mark_positive i).mp hy
      subst i
      exact Set.mem_singleton_iff.mpr hix.symm
    · rintro x rfl
      exact ⟨hm1A, Set.mem_range_self 1⟩
  exact ⟨⟨E, P, hContains, hbase, hMarks⟩⟩

theorem cap_arc_class (hJ : JordanSchoenflies) (c2b : ArcNonseparation)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (cm : MixedEndpointIsotopy) (a : ProperArc) (hf : a.first = 1) (hl : a.last = 0)
    (hcap : a.carrier ⊆ closure positiveSide) (he : Essential a.carrier) :
    classOf (⟨a.toArc, he⟩ : EssentialArc) = classOf (candidate c2b) := by
  obtain ⟨E⟩ := exists_capEnvelope hJ ci cl
  have hOne : mark 1 ∈ interior E.disk :=
    (E.inside_marks.symm ▸ Set.mem_singleton (mark 1)).1
  let P : Topo.DiskArc.JordanDiskCharts.Patch.OnePatch E.disk :=
    ⟨E.patch, 1, E.inside_marks, ⟨0, E.boundary_base⟩⟩
  have ha0 : a.reverse.param 0 = mark 0 := a.reverse.start.trans (congrArg mark hl)
  have ha1 : a.reverse.param 1 = mark 1 := a.reverse.finish.trans (congrArg mark hf)
  have hq0 : quarterParam 0 = mark 0 := quarterWitness.start
  have hq1 : quarterParam 1 = mark 1 := quarterWitness.finish
  have hcontained : ∀ s, a.reverse.param s ∈ E.disk := by
    intro s
    by_cases hs0 : s = 0
    · rw [hs0, ha0]
      exact E.patch.closed.closure_eq ▸ frontier_subset_closure E.boundary_base
    by_cases hs1 : s = 1
    · rw [hs1, ha1]
      exact interior_subset hOne
    apply interior_subset
    apply E.contains
    exact ⟨hcap (a.reverse_carrier ▸ Set.mem_range_self s),
      fun hm ↦ a.reverse.avoids s hs0 hs1 (by
        rw [Set.mem_singleton_iff.mp hm]; exact Set.mem_range_self 0)⟩
  have hin : ∀ s, s ≠ 0 → s ≠ 1 → a.reverse.param s ∈ interior E.disk := by
    intro s hs0 hs1
    apply E.contains
    exact ⟨hcap (a.reverse_carrier ▸ Set.mem_range_self s),
      fun hm ↦ a.reverse.avoids s hs0 hs1 (by
        rw [Set.mem_singleton_iff.mp hm]; exact Set.mem_range_self 0)⟩
  let A : Topo.DiskArc.JordanDiskCharts.Patch.Segment E.disk 0 1 := {
    curve := a.reverse.param
    injective := (a.reverse.segment (by simp [ProperArc.reverse, hf, hl])).injective
    distinct := by decide
    source := a.reverse.start.trans (congrArg mark hl)
    target := a.reverse.finish.trans (congrArg mark hf)
    contained := hcontained
    inside := hin
    avoids := a.reverse.avoids }
  have hqcap : quarterArc.1 ⊆ closure positiveSide := by
    rintro x ⟨s, rfl⟩
    by_cases hs0 : s = 0
    · subst s
      have hh : mark 0 ∈ closure positiveSide := by
        obtain ⟨J⟩ := hJ ⟨loopParam, loopParam_continuous⟩ loopParam_injective
        obtain ⟨bp, _, _, hp, _⟩ := jordan_signs J
        rw [← hp]
        exact frontier_subset_closure (J.boundary bp |>.symm ▸
          (⟨1, loopParam_one⟩ : mark 0 ∈ Set.range loopParam))
      rw [hq0]
      exact hh
    · exact subset_closure (show quarterParam s ∈ positiveSide from quarter_height_pos hs0)
  let B : Topo.DiskArc.JordanDiskCharts.Patch.Segment E.disk 0 1 := {
    curve := ⟨quarterParam, quarterParam_continuous⟩
    injective := quarterParam_injective
    distinct := by decide
    source := quarterWitness.start
    target := quarterWitness.finish
    contained s := by
      by_cases hs0 : s = 0
      · change quarterParam s ∈ E.disk
        rw [hs0, hq0]
        exact E.patch.closed.closure_eq ▸ frontier_subset_closure E.boundary_base
      · by_cases hs1 : s = 1
        · change quarterParam s ∈ E.disk
          rw [hs1, hq1]
          exact interior_subset hOne
        · exact interior_subset (E.contains ⟨hqcap (Set.mem_range_self s),
            fun hm ↦ quarterWitness.avoids s hs0 hs1 (by
              change quarterParam s ∈ marks
              have he : quarterParam s = mark 0 := Set.mem_singleton_iff.mp hm
              rw [he]; exact Set.mem_range_self 0)⟩)
    inside s hs0 hs1 := E.contains ⟨hqcap (Set.mem_range_self s),
      fun hm ↦ quarterWitness.avoids s hs0 hs1 (by
        change quarterParam s ∈ marks
        have he : quarterParam s = mark 0 := Set.mem_singleton_iff.mp hm
        rw [he]; exact Set.mem_range_self 0)⟩
    avoids := quarterWitness.avoids }
  have hv := Topo.DiskArc.JordanDiskCharts.Patch.one_class_unique c2b cm P
    (Topo.DiskArc.Patch.patchCoordinates E.patch) ⟨0, E.boundary_base⟩ A B
  have hA : A.essentialArc c2b = (⟨a.toArc, he⟩ : EssentialArc) :=
    Subtype.ext (Subtype.ext a.reverse_carrier)
  have hB : B.essentialArc c2b = candidate c2b := Subtype.ext (Subtype.ext rfl)
  change classOf (A.essentialArc c2b) = classOf (B.essentialArc c2b) at hv
  rwa [hA, hB] at hv

end Topo.MarkedSphere.HatcherSurgery.Concrete
