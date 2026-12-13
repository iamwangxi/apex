import Topo.ArcSurgerySideSplit

/-! The three independent geometric tasks give a two-piece actual disk
assembly: one initial crossing prefix and the whole remaining old back. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.Reduction
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

/-- Only continuity, connectedness and the existing complementary disk
theorem are needed to choose the parent's side of a given actual normal. -/
theorem parent_with_entry (hJ : JordanSchoenflies) {E R O N : Set Space}
    (P : DiskPatch E) (hO : IsOpen O) (hN : IsOpen N)
    (g : C(unitInterval, Space)) (h0 : g 0 ∈ N ∩ O)
    (hboundary : ∀ x ∈ N, x ∈ frontier E ↔ x ∈ R)
    (hfree : ∀ t, 0 < t → g t ∉ R) :
    ∃ E' : Set Space, ∃ _P' : DiskPatch E', frontier E' = frontier E ∧
      (∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g t ∈ interior E' ∩ O) := by
  obtain ⟨ε, hε, hsmall⟩ := NormalEntry.initial_open_segment g (hN.inter hO) h0
  let S := g '' Set.Ioc (0 : unitInterval) ε
  have hpre : IsPreconnected S := isPreconnected_Ioc.image g g.continuous.continuousOn
  have hcover : S ⊆ interior E ∪ Eᶜ := by
    rintro y ⟨t, ht, rfl⟩
    have hnotfront : g t ∉ frontier E :=
      fun hf ↦ hfree t ht.1 ((hboundary (g t) (hsmall t ht.2).1).mp hf)
    by_cases hy : g t ∈ E
    · left
      by_contra hn
      exact hnotfront (P.closed.frontier_eq ▸ ⟨hy, hn⟩)
    · exact Or.inr hy
  have hdis : Disjoint (interior E) Eᶜ :=
    Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
  rcases hpre.subset_or_subset isOpen_interior P.closed.isOpen_compl hdis hcover with hi | ho
  · refine ⟨E, P, rfl, ε, hε, ?_⟩
    intro t ht0 htε
    exact ⟨hi ⟨t, ⟨ht0, htε.le⟩, rfl⟩, (hsmall t htε.le).2⟩
  · obtain ⟨E', ⟨P'⟩, _, hinside, hfront⟩ := exists_complement_patch hJ P
    refine ⟨E', P', hfront, ε, hε, ?_⟩
    intro t ht0 htε
    refine ⟨?_, (hsmall t htε.le).2⟩
    rw [hinside]
    exact ho ⟨t, ⟨ht0, htε.le⟩, rfl⟩

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- The suffix supplied by the initial-prefix task has one selected actual
parent across its entire length, including its marked terminal endpoint. -/
theorem suffix_parent (hJ : JordanSchoenflies) (hBoundary : OldArcBoundary)
    {c : unitInterval} (hc0 : 0 < c) (hc1 : c < 1)
    (hback : D.raw.param '' Set.Icc c 1 ⊆ Set.range D.back)
    (hsep : Disjoint (D.raw.param '' Set.Icc c 1) (Set.range D.stem))
    (B : PositiveBands.Data D 0 c) : Nonempty (ExtensionParent D (t := 1) B) := by
  let S := D.raw.param '' Set.Icc c 1
  have hxc : D.raw.param c ∈ S := ⟨c, ⟨le_rfl, c.2.2⟩, rfl⟩
  have hxm : D.raw.param c ∉ marks := D.raw.avoids c hc0.ne' hc1.ne
  have hxa : D.raw.param c ∈ a.toArc.interior := ⟨D.back_subset_old (hback hxc), hxm⟩
  have hcut : D.raw.param c ≠ w.param D.time := by
    intro he
    apply Set.disjoint_left.mp hsep hxc
    refine ⟨1, ?_⟩
    change w.param (affI 0 D.time 1) = D.raw.param c
    rw [affI_one, he]
  obtain ⟨E, P, haE, hBoundaryLocal⟩ := hBoundary a
  obtain ⟨U₀, hU₀, hxU₀, hboundary₀⟩ := hBoundaryLocal (D.raw.param c) hxa
  obtain ⟨N, hN, hxN, hRawOld⟩ := Global.back_local_eq D (hback hxc) hxm hcut
  let O := (Set.range D.stem)ᶜ
  have hO : IsOpen O := (isCompact_range D.stem.continuous).isClosed.isOpen_compl
  have hSO : S ⊆ O := fun y hy ↦ fun hs ↦ Set.disjoint_left.mp hsep hy hs
  have hlocal : ∀ y ∈ U₀ ∩ N, y ∈ frontier E ↔ y ∈ D.raw.carrier := by
    intro y hy
    rw [hboundary₀ y hy.1]
    constructor
    · intro hya
      have hr : y ∈ D.raw.carrier ∩ N :=
        hRawOld.symm ▸ (show y ∈ a.carrier ∩ N from ⟨hya, hy.2⟩)
      exact hr.1
    · intro hyr
      have ha : y ∈ a.carrier ∩ N :=
        hRawOld ▸ (show y ∈ D.raw.carrier ∩ N from ⟨hyr, hy.2⟩)
      exact ha.1
  let g := RectSeam.fiber B.map 1
  have hg0 : g 0 = D.raw.param c := by
    change B.map (1, 0) = _
    rw [B.base, affI_one]
  obtain ⟨E', P', hfront, hentry⟩ := parent_with_entry hJ P hO (hU₀.inter hN) g
    (hg0.symm ▸ ⟨⟨hxU₀, hxN⟩, hSO hxc⟩) hlocal
      (fun t ht ↦ (PositiveBands.normal_free D B 1 ht.ne').1)
  have haE' : a.carrier ⊆ frontier E' := hfront.symm ▸ haE
  have hsource : S ⊆ frontier E' := fun y hy ↦ haE' (D.back_subset_old (hback hy))
  have hR : (D.raw.carrier ∩ E') ∩ O ⊆ frontier E' := by
    rintro y ⟨⟨hyR, _⟩, hyO⟩
    rw [D.raw_carrier] at hyR
    rcases hyR with hs | hb
    · exact False.elim (hyO hs)
    · exact haE' (D.back_subset_old hb)
  have hA : Disjoint a.toArc.interior (interior E' ∩ O) := by
    apply Set.disjoint_left.mpr
    intro y hyA hi
    exact (haE' hyA.1).2 hi.1
  exact ⟨⟨E', P', O, hO, hSO, hsource, hR, hA,
    U₀ ∩ N, hU₀.inter hN, ⟨hxU₀, hxN⟩,
      (fun y hy ↦ hfront.symm ▸ hlocal y hy), hentry⟩⟩

/-- Two actual complete pieces suffice; no arbitrarily small-step
termination assumption or implementation of the three tasks is imported. -/
theorem nonloopDiskSide_of_specs (hJ : JordanSchoenflies)
    (hMatching : WholeIntervalMatching) (hInitial : InitialCrossingPrefix)
    (hBoundary : OldArcBoundary) : SurgerySpecifications.NonloopDiskSide := by
  intro β w a D hf he hne
  obtain ⟨c, hmid, hc1, hback, hsep, ⟨B⟩⟩ := hInitial β w a D hf he hne
  have hc0 : (0 : unitInterval) < c :=
    (show (0 : unitInterval) < mid by change (0 : ℝ) < 1 / 2; norm_num).trans hmid
  obtain ⟨parent⟩ := suffix_parent D hJ hBoundary hc0 hc1 hback hsep B
  obtain ⟨extension⟩ := hMatching β w a D hne 0 c 1 hc0 hc1 B parent
  obtain ⟨full⟩ := Assembly.advance_matched D hJ hne hc0 hc1
    extension.left extension.right extension.matching
  exact Assembly.finish_band D hJ full

end Topo.MarkedSphere.ArcSurgerySideSplit.Reduction
