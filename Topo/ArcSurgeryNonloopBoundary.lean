import Topo.ArcSurgeryHalfWindowGuard

/-! Local frontier recognition for a proper boundary subarc, and removal
of the first cut point from the residual beta support. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

/-- Away from its marked ends, a boundary subarc is locally the full frontier. -/
theorem boundary_subarc_neighborhood {E : Set Space} (P : DiskPatch E)
    (a : ProperArc) (hne : a.first ≠ a.last) (hfront : a.carrier ⊆ frontier E)
    {x : Space} (hx : x ∈ a.carrier \ marks) :
    ∃ O : Set Space, IsOpen O ∧ x ∈ O ∧ frontier E ∩ O = a.carrier ∩ O := by
  obtain ⟨μ, _, _, _, hmeet, hcover⟩ :=
    exists_complementary_arc P (a.segment hne).injective hfront
  have hclosed : IsClosed (Set.range μ) := (isCompact_range μ.continuous).isClosed
  have hxμ : x ∉ Set.range μ := by
    intro hm
    have hxends : x ∈ ({a.param 0, a.param 1} : Set Space) := hmeet ▸ ⟨hx.1, hm⟩
    rcases Set.mem_insert_iff.mp hxends with he | he
    · exact hx.2 (he ▸ (a.start ▸ Set.mem_range_self a.first))
    · exact hx.2 ((Set.mem_singleton_iff.mp he) ▸
        (a.finish ▸ Set.mem_range_self a.last))
  refine ⟨(Set.range μ)ᶜ, hclosed.isOpen_compl, hxμ, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    rw [hcover] at hy
    exact ⟨hy.resolve_right hn, hn⟩
  · rintro ⟨hy, hn⟩
    exact ⟨hfront hy, hn⟩

/-- The forward beta half is outside on any chart that sees only the raw
part of the frontier. The frontier need not globally equal the raw carrier. -/
theorem forward_half_outside_local (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    {E : Set Space} (P : DiskPatch E)
    (hfree : Disjoint a.toArc.interior (interior E))
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = w.param D.time)
    (hFa : ∀ z, F z ∈ a.carrier ↔ z.1.im = 0)
    (hFb : ∀ z, F z ∈ β.1 ↔ z.1.re = 0)
    (hlocal : ∀ z, F z ∈ frontier E → F z ∈ D.raw.carrier) :
    ∃ positive : Bool,
      (∀ z : GenusTwo.Disk, z.1.re = 0 →
        (F z ∈ w.param '' Set.Icc (0 : unitInterval) D.time ↔ height positive z.1 ≤ 0)) ∧
      F '' Connection.horizontalHalf positive ⊆ Eᶜ := by
  obtain ⟨positive, hstem⟩ := stem_side_in_chart w D.time hFi hF0 hFb
  have hnotraw : ∀ z ∈ Connection.horizontalHalf positive, F z ∉ D.raw.carrier := by
    intro z hz hr
    have hh := (horizontalHalf_iff positive z).mp hz
    rw [D.raw_carrier] at hr
    rcases hr with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hm : F z ∈ w.param '' Set.Icc (0 : unitInterval) D.time :=
        ⟨affI 0 D.time s, affI_mem_Icc D.time_pos.le s, hs⟩
      have hb : F z ∈ β.1 := by
        obtain ⟨u, _, hu⟩ := hm
        exact w.image ▸ (show F z ∈ Set.range w.param from ⟨u, hu⟩)
      exact hh.2.not_ge ((hstem z ((hFb z).mp hb)).mp hm)
    · have ha := (hFa z).mp (D.back_subset_old ⟨s, hs⟩)
      have hz0 : height positive z.1 = 0 := by cases positive <;> simp [height, ha]
      exact hh.2.ne' hz0
  have hpre := (Connection.horizontalHalf_preconnected positive).image F F.continuous.continuousOn
  have hcover : F '' Connection.horizontalHalf positive ⊆ interior E ∪ Eᶜ := by
    rintro y ⟨z, hz, rfl⟩
    by_cases he : F z ∈ E
    · left
      by_contra hn
      exact hnotraw z hz (hlocal z (P.closed.frontier_eq ▸ ⟨he, hn⟩))
    · exact Or.inr he
  have hdis : Disjoint (interior E) Eᶜ :=
    Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
  have hcase := hpre.subset_or_subset isOpen_interior P.closed.isOpen_compl hdis hcover
  refine ⟨positive, hstem, ?_⟩
  rcases hcase with hin | hout
  · have hO := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
    have hτcl : D.oldTime ∈ closure (Set.Ioo D.oldTime (1 : unitInterval)) := by
      rw [closure_Ioo D.oldTime_lt_one.ne]
      exact ⟨le_rfl, D.oldTime.2.2⟩
    have hc : a.param D.oldTime ∈ closure D.forwardInterior :=
      image_closure_subset_closure_image a.param.continuous ⟨D.oldTime, hτcl, rfl⟩
    rw [← D.hit] at hc
    obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ := mem_closure_iff.mp hc _ hO
      ⟨⟨0, by simp⟩, by change ‖(0 : ℂ)‖ < 1; simp, hF0⟩
    have hnr : F v ∉ D.raw.carrier :=
      fun hr ↦ Set.disjoint_left.mp D.forwardInterior_disjoint_raw hy hr
    obtain ⟨u, hu, hue⟩ := hy
    have hm : F v ∉ marks := hue ▸ a.avoids u
      (ne_of_gt (D.oldTime_pos.trans hu.1)) (ne_of_lt hu.2)
    have ha : F v ∈ a.toArc.interior := ⟨⟨u, hue⟩, hm⟩
    have him0 := (hFa v).mp ha.1
    have hnE : F v ∉ E := by
      intro he
      have hnI : F v ∉ interior E := fun hi ↦ Set.disjoint_left.mp hfree ha hi
      exact hnr (hlocal v (P.closed.frontier_eq ▸ ⟨he, hnI⟩))
    let s := sgn1 v.1.re
    let t : ℝ := if positive then 1 else -1
    have hs0 : s ≠ 0 := by
      rcases sgn1_cases v.1.re with he | he <;> rw [show s = _ from he] <;> norm_num
    have ht0 : t ≠ 0 := by cases positive <;> norm_num [t]
    have hvs : 0 ≤ v.1.re * s := by
      by_cases he : v.1.re = 0
      · simp [he]
      · exact (sgn1_mul_pos he).le
    have hvcl : v ∈ closure (sector s t) := mem_closure_sector hs0 ht0 hv hvs
      (by rw [him0, zero_mul])
    have hsub : sector s t ⊆ Connection.horizontalHalf positive := by
      intro z hz
      rw [horizontalHalf_iff]
      refine ⟨hz.1, ?_⟩
      have hh := hz.2.2
      cases positive <;> simp only [t, height, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
      · nlinarith
      · simpa using hh
    have hvc : F v ∈ closure (F '' sector s t) :=
      image_closure_subset_closure_image F.continuous ⟨v, hvcl, rfl⟩
    have himage : F '' sector s t ⊆ E := by
      rintro y ⟨z, hz, rfl⟩
      exact interior_subset (hin ⟨z, hsub hz, rfl⟩)
    exact False.elim (hnE (closure_minimal himage P.closed hvc))
  · exact hout

theorem cut_residual_free_neighborhood (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E))
    {O : Set Space} (hO : IsOpen O) (hxO : w.param D.time ∈ O) :
    ∃ U : Set Space, IsOpen U ∧ w.param D.time ∈ U ∧ U ⊆ O ∧
      Disjoint U (β.interior ∩ interior E) := by
  have hm : w.param D.time ∉ marks := by
    rw [D.hit]
    exact a.avoids D.oldTime D.oldTime_zero D.oldTime_one
  have hxβ : w.param D.time ∈ β.1 := w.image.subset (Set.mem_range_self D.time)
  have hx : w.param D.time ∈ a.toArc.interior ∩ β.interior :=
    ⟨⟨⟨D.oldTime, D.hit.symm⟩, hm⟩, ⟨hxβ, hm⟩⟩
  have hxraw : w.param D.time ∈ D.raw.carrier := by
    rw [D.raw_carrier]
    exact Or.inr ⟨0, by change a.param (affI D.oldTime 0 0) = _; rw [affI_zero, D.hit]⟩
  obtain ⟨N, hN, hxN, hlocal⟩ := boundary_subarc_neighborhood P D.raw hne hfront ⟨hxraw, hm⟩
  obtain ⟨F, hFi, hF0, hFO, _, hFa, hFb⟩ := exists_corner_disc (hf.2 _ hx)
    (hO.inter hN) ⟨hxO, hxN⟩
  have hFlocal : ∀ z, F z ∈ frontier E → F z ∈ D.raw.carrier := by
    intro z hz
    exact (hlocal ▸ (show F z ∈ frontier E ∩ N from ⟨hz, (hFO (Set.mem_range_self z)).2⟩)).1
  obtain ⟨positive, hstem, hout⟩ :=
    forward_half_outside_local hJ D P hfree hFi hF0 hFa hFb hFlocal
  let U := F '' SurfaceCurves.diskInterior
  refine ⟨U, GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi,
    ⟨⟨0, by simp⟩, by change ‖(0 : ℂ)‖ < 1; simp, hF0⟩,
    (by rintro y ⟨z, _, rfl⟩; exact (hFO (Set.mem_range_self z)).1), ?_⟩
  apply Set.disjoint_left.mpr
  rintro y ⟨z, hz, rfl⟩ ⟨hzβ, hzE⟩
  by_cases hh : height positive z.1 ≤ 0
  · obtain ⟨u, hu, hue⟩ := (hstem z ((hFb z).mp hzβ.1)).mpr hh
    have hfr := D.stem_on_frontier_of_subset (β := β) hfront u hu.2
    exact (hue ▸ hfr).2 hzE
  · exact hout ⟨z, (horizontalHalf_iff positive z).mpr ⟨hz, not_le.mp hh⟩, rfl⟩
      (interior_subset hzE)

theorem cut_not_residual (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E)) :
    w.param D.time ∉ closure (β.interior ∩ interior E) := by
  obtain ⟨U, hU, hxU, _, hd⟩ := cut_residual_free_neighborhood hJ D hf hne P hfront hfree
    isOpen_univ (Set.mem_univ _)
  intro hc
  obtain ⟨y, hyU, hyr⟩ := mem_closure_iff.mp hc _ hU hxU
  exact Set.disjoint_left.mp hd hyU hyr

theorem residual_supported_retained (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last)
    {E : Set Space} (P : DiskPatch E) (hfront : D.raw.carrier ⊆ frontier E)
    (hfree : Disjoint a.toArc.interior (interior E)) :
    (D.raw.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ D.retained := by
  intro x hx
  rcases D.residual_supported_of_subset (β := β) hfront hx with hr | he
  · exact hr
  · have heq : x = w.param D.time := Set.mem_singleton_iff.mp he
    exact False.elim (cut_not_residual hJ D hf hne P hfront hfree (heq ▸ hx.2))

end Topo.MarkedSphere.HatcherSurgery.Nonloop
