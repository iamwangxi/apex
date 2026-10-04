import Topo.HatcherSurgeryConcreteHatcher

/-! A complete first-crossing Hatcher certificate for the concrete singleton:
the replacement is the class of the actual essential raw cut branch. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Topo.PLBigonSurgery Complex.FiniteSurgeryChain

def CutData.map {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc}
    (D : CutData w a) (h : FixedHomeomorph) : CutData (w.map h) (a.map h) where
  time := D.time
  oldTime := D.oldTime
  time_zero := D.time_zero
  time_one := D.time_one
  oldTime_zero := D.oldTime_zero
  oldTime_one := D.oldTime_one
  hit := congrArg h.1 D.hit
  before u hu := by
    intro hx
    change h.1 (w.param u) ∈ (a.map h).carrier \ marks at hx
    rw [ProperArc.map_carrier] at hx
    obtain ⟨y, hy, hyx⟩ := hx.1
    have he : y = w.param u := h.1.injective hyx
    exact D.before u hu ⟨he ▸ hy, fun hm ↦ hx.2 ((h.mem_marks _).mpr hm)⟩

theorem CutData.map_raw_carrier {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc}
    (D : CutData w a) (h : FixedHomeomorph) :
    (D.map h).raw.carrier = h.1 '' D.raw.carrier := by
  rw [(D.map h).raw_carrier, D.raw_carrier, Set.image_union]
  change Set.range (h.1 ∘ D.stem) ∪ Set.range (h.1 ∘ D.back) = _
  rw [Set.range_comp, Set.range_comp]

namespace Concrete
open Topo.RealRibbon.Examples

theorem loop_in_positive_closure (hJ : JordanSchoenflies) :
    loopArc.1 ⊆ closure positiveSide := by
  obtain ⟨J⟩ := hJ ⟨loopParam, loopParam_continuous⟩ loopParam_injective
  obtain ⟨bp, _, _, hp, _⟩ := jordan_signs J
  intro x hx
  rw [← hp]
  exact frontier_subset_closure ((J.boundary bp).symm ▸ hx)

theorem raw_in_cap {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc}
    (D : CutData w a) (hJ : JordanSchoenflies) (hf : w.first = 1)
    (ha : a.carrier = loopArc.1) : D.raw.carrier ⊆ closure positiveSide := by
  let T := w.param '' Set.Iio D.time
  have hT : IsPreconnected T := isPreconnected_Iio.image w.param w.continuous.continuousOn
  have hmiss : T ⊆ loopArc.1ᶜ := by
    rintro x ⟨u, hu, rfl⟩ hx
    by_cases hu0 : u = 0
    · change w.param u ∈ Set.range loopParam at hx
      rw [loop_range_height] at hx
      rw [hu0, w.start, hf] at hx
      norm_num [height, mark, markVector, PiLp.single_apply] at hx
    · have hu1 : u ≠ 1 := ne_of_lt (hu.trans D.time_lt_one)
      exact D.before u hu ⟨ha.symm ▸ hx, w.avoids u hu0 hu1⟩
  have hcover : T ⊆ positiveSide ∪ negativeSide := sign_sides_cover.symm ▸ hmiss
  have hOne : mark 1 ∈ T := ⟨0, D.time_pos, w.start.trans (congrArg mark hf)⟩
  have hPos : T ⊆ positiveSide := by
    rcases hT.subset_or_subset sign_sides_open.1 sign_sides_open.2 sign_sides_disjoint hcover
      with h | h
    · exact h
    · exact False.elim (((mark_negative 1).mp (h hOne)).2 rfl)
  intro x hx
  rw [D.raw_carrier] at hx
  rcases hx with ⟨s, rfl⟩ | hx
  · have hs := (affI_mem_Icc D.time_pos.le s).2
    by_cases he : affI 0 D.time s = D.time
    · change w.param (affI 0 D.time s) ∈ closure positiveSide
      rw [he]
      apply loop_in_positive_closure hJ
      exact ha ▸ (show w.param D.time ∈ a.carrier from ⟨D.oldTime, D.hit.symm⟩)
    · exact subset_closure (hPos ⟨affI 0 D.time s, lt_of_le_of_ne hs he, rfl⟩)
  · have hback : x ∈ a.carrier := by
      obtain ⟨s, hs⟩ := hx
      exact ⟨affI D.oldTime 0 s, hs⟩
    exact loop_in_positive_closure hJ (ha ▸ hback)

theorem proper_first_of_loop_carrier (a : ProperArc) (ha : a.carrier = loopArc.1) :
    a.first = 0 := by
  have hm : mark a.first ∈ loopArc.1 := ha ▸ (show mark a.first ∈ a.carrier from
    ⟨0, a.start⟩)
  have he : a.first ∈ loopArc.ends := (mem_endpoints _ _).mpr hm
  rw [loop_ends] at he
  exact Finset.mem_singleton.mp he

theorem source_of_concrete_cut {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {c2a : JordanSchoenflies} {c2b : ArcNonseparation}
    (P : FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness) : P.source = classOf (old c2a) := by
  have hu := P.source_used
  rw [sourceLabels] at hu
  exact Finset.mem_singleton.mp hu

theorem concrete_branch_class {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {c2a : JordanSchoenflies} {c2b : ArcNonseparation}
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit) (cm : MixedEndpointIsotopy)
    (P : FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness) : classOf P.cut.arc = classOf (candidate c2b) := by
  have hsource := source_of_concrete_cut P
  have hsf : P.source = P.firstHit.selected := P.source_image
  have hsel : P.firstHit.selected = classOf (old c2a) := hsf.symm.trans hsource
  have hr := P.family.class_eq_on P.firstHit.selected_mem
  obtain ⟨H, hH⟩ := (classOf_eq_iff (old c2a) (P.family.rep P.firstHit.selected)).mp
    (hr.trans hsel).symm
  let h := isotopySlice H 1
  change h.1 '' loopArc.1 = (P.family.rep P.firstHit.selected).1.1 at hH
  let a := P.cut.oldParam.map h.symm
  let D := P.cut.data.map h.symm
  have ha : a.carrier = loopArc.1 := by
    change (P.cut.oldParam.map h.symm).carrier = _
    rw [ProperArc.map_carrier, P.cut.old_carrier, ← hH]
    change h.1.symm '' (h.1 '' loopArc.1) = _
    rw [Set.image_image]
    simp
  have hfirst : D.raw.first = 1 := rfl
  have hlast : D.raw.last = 0 := proper_first_of_loop_carrier a ha
  have hcap : D.raw.carrier ⊆ closure positiveSide := raw_in_cap D c2a rfl ha
  have he : Essential D.raw.carrier := by
    change Essential (P.cut.data.map h.symm).raw.carrier
    rw [P.cut.data.map_raw_carrier]
    exact (essential_image h.symm P.cut.data.raw.carrier).mpr P.cut.essential
  let R : EssentialArc := ⟨D.raw.toArc, he⟩
  have hR : R = P.cut.arc.map h.symm :=
    Subtype.ext (Subtype.ext (P.cut.data.map_raw_carrier h.symm))
  have hclass : classOf P.cut.arc = classOf R := by
    rw [hR]
    exact classOf_isotopy_map P.cut.arc H.symm
  exact hclass.trans (cap_arc_class c2a c2b ci cl cm D.raw hfirst hlast hcap he)

theorem concrete_pushed_branch {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {c2a : JordanSchoenflies} {c2b : ArcNonseparation}
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit) (cm : MixedEndpointIsotopy)
    (P : FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness) :
    AmbientIsotopic marks P.cut.arc.1.1 (candidate c2b).1.1 ∧
      FiniteCrossings (candidate c2b).1 (base c2b).1 ∧
      crossingCount (candidate c2b).1 (base c2b).1 = 0 ∧
      Disjoint (candidate c2b).1.interior (old c2a).1.interior := by
  have hd := candidate_disjoint_base c2b
  have hf := FiniteCrossings.of_disjoint hd
  exact ⟨(classOf_eq_iff P.cut.arc (candidate c2b)).mp (concrete_branch_class ci cl cm P),
    hf, (crossingCount_eq_zero_iff hf).mpr hd, candidate_disjoint_old c2a c2b⟩

theorem concrete_actual_crossing_drop {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {c2a : JordanSchoenflies} {c2b : ArcNonseparation}
    (P : FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness) :
    crossingCount (candidate c2b).1 (base c2b).1 <
      crossingCount (P.family.rep P.firstHit.selected).1 (base c2b).1 := by
  have hd := candidate_disjoint_base c2b
  have hf := FiniteCrossings.of_disjoint hd
  rw [(crossingCount_eq_zero_iff hf).mpr hd,
    P.family.minimal _ P.firstHit.selected_mem P.firstHit.selected_ne_base]
  exact P.firstHit.positive

theorem concrete_hatcher_step (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (cm : MixedEndpointIsotopy)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    ∃ P : FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness,
      ∃ S : SurgeryStep ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
        (inclusionMap c2a), S.source = P.source ∧ S.replacement = classOf P.cut.arc := by
  obtain ⟨P⟩ := concrete_first_cut ht hg hc hs ci cl hm c2a c2b
  refine ⟨P, concreteSurgeryStep ht hg hc hs c2a c2b, ?_, ?_⟩
  · exact (source_of_concrete_cut P).symm
  · exact (concrete_branch_class ci cl cm P).symm

end Concrete
end Topo.MarkedSphere.HatcherSurgery
