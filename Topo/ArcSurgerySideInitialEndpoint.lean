import Topo.ArcSurgerySideInitialParent

/-! Both physical sides of a marked initial ray can be selected by the incoming normal. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit.InitialEndpoint
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

theorem ray_neighborhood (hJ : JordanSchoenflies)
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F) :
    IsOpen ((F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) ∩
      (F '' {z : GenusTwo.Disk | z.1.re ≤ 0})ᶜ) := by
  have hC : IsClosed {z : GenusTwo.Disk | z.1.re ≤ 0} :=
    isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  exact (HalfWindow.small_round_image_open hJ hFi).inter
    (hC.isCompact.image F.continuous).isClosed.isOpen_compl

theorem select_side (hJ : JordanSchoenflies) {R : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hFR : ∀ z, F z ∈ R ↔ z.1.im = 0 ∧ 0 ≤ z.1.re)
    (g : C(unitInterval, Space))
    (h0 : g 0 ∈ (F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) ∩
      (F '' {z : GenusTwo.Disk | z.1.re ≤ 0})ᶜ)
    (hg : ∀ u, 0 < u → g u ∉ R) :
    ∃ b : Bool, ∃ ε : unitInterval, 0 < ε ∧
      ∀ u, 0 < u → u ≤ ε → g u ∈ interior (HalfWindow.chartHalfDisk F b) := by
  let U := (F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) ∩
    (F '' {z : GenusTwo.Disk | z.1.re ≤ 0})ᶜ
  obtain ⟨ε, hε, hprefix⟩ := NormalEntry.initial_open_segment g
    (ray_neighborhood hJ F hFi) h0
  let S := g '' Set.Ioc (0 : unitInterval) ε
  have hpre : IsPreconnected S := isPreconnected_Ioc.image g g.continuous.continuousOn
  have hcover : S ⊆ interior (HalfWindow.chartHalfDisk F true) ∪
      interior (HalfWindow.chartHalfDisk F false) := by
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨⟨z, hz, he⟩, hn⟩ := hprefix u hu.2
    have hre : 0 < z.1.re := not_le.mp (fun h ↦ hn ⟨z, h, he⟩)
    have him : z.1.im ≠ 0 := fun h ↦ hg u hu.1 (he ▸ (hFR z).mpr ⟨h, hre.le⟩)
    rcases lt_or_gt_of_ne him with hn | hp
    · right
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, by change 0 < -z.1.im; linarith⟩, he⟩
    · left
      rw [HalfWindow.chartHalfDisk_inside hJ hFi]
      exact ⟨z, ⟨hz, hp⟩, he⟩
  rcases hpre.subset_or_subset isOpen_interior isOpen_interior
      (NormalEntry.half_interiors_disjoint hJ hFi) hcover with hp | hn
  · exact ⟨true, ε, hε, fun u hu hεu ↦ hp ⟨u, ⟨hu, hεu⟩, rfl⟩⟩
  · exact ⟨false, ε, hε, fun u hu hεu ↦ hn ⟨u, ⟨hu, hεu⟩, rfl⟩⟩

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem prepend_ray (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hne : D.raw.first ≠ D.raw.last) {c t : unitInterval}
    (hc0 : 0 < c) (hc1 : c < 1) (hct : c < t)
    (hcut : D.raw.param c ≠ w.param D.time) (B : PositiveBands.Data D c t)
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = D.raw.param 0)
    (hFR : ∀ z, F z ∈ D.raw.carrier ↔ z.1.im = 0 ∧ 0 ≤ z.1.re)
    (hFa : Disjoint (Set.range F) a.carrier)
    (hsource : D.raw.param '' Set.Icc (0 : unitInterval) c ⊆
      F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) :
    Nonempty (PositiveBands.Data D 0 t) := by
  let U := (F '' {z : GenusTwo.Disk | ‖z.1‖ < 1 / 2}) ∩
    (F '' {z : GenusTwo.Disk | z.1.re ≤ 0})ᶜ
  have hcU : D.raw.param c ∈ U := by
    obtain ⟨z, hz, he⟩ := hsource ⟨c, ⟨hc0.le, le_rfl⟩, rfl⟩
    have hzr := (hFR z).mp (he.symm ▸ Set.mem_range_self c)
    have hre : 0 < z.1.re := lt_of_le_of_ne hzr.2 (by
      intro hh
      have hez : z = ⟨0, by simp⟩ := Subtype.ext (Complex.ext hh.symm hzr.1)
      have hc : c = 0 := (D.raw.segment hne).injective
        (he.symm.trans (hez ▸ hF0))
      exact hc0.ne' hc)
    refine ⟨⟨z, hz, he⟩, ?_⟩
    rintro ⟨q, hq, hqe⟩
    have hqz : q = z := hFi (hqe.trans he.symm)
    exact hre.not_ge (hqz ▸ hq)
  let g := RectSeam.fiber B.map 0
  have hg0 : g 0 = D.raw.param c := by
    change B.map (0, 0) = _
    rw [B.base, affI_zero]
  obtain ⟨b, ε, hε, hentry⟩ := select_side hJ F hFi hFR g (hg0 ▸ hcU)
    (fun u hu ↦ (PositiveBands.normal_free D B 0 hu.ne').1)
  let E := HalfWindow.chartHalfDisk F b
  obtain ⟨P⟩ := HalfWindow.chartHalfDisk_patch hJ hFi b
  have hEF : E ⊆ Set.range F := by
    change HalfWindow.chartHalfDisk F b ⊆ Set.range F
    rw [HalfWindow.chartHalfDisk_carrier]
    rintro y ⟨z, _, rfl⟩
    exact Set.mem_range_self z
  have hR : Disjoint D.raw.carrier (interior E) := by
    change Disjoint D.raw.carrier (interior (HalfWindow.chartHalfDisk F b))
    rw [HalfWindow.chartHalfDisk_inside hJ hFi]
    apply Set.disjoint_left.mpr
    rintro y hy ⟨z, hz, rfl⟩
    have him := ((hFR z).mp hy).1
    have hh := hz.2
    cases b <;> simp [HalfWindow.height, him] at hh
  have hAfree : Disjoint a.toArc.interior (interior E) :=
    Set.disjoint_left.mpr (fun y hy hi ↦ Set.disjoint_left.mp hFa
      (hEF (interior_subset hi)) hy.1)
  have hfront : ∀ y ∈ U, y ∈ frontier E ↔ y ∈ D.raw.carrier := by
    rintro y ⟨⟨z, hz, rfl⟩, hn⟩
    have hre : 0 < z.1.re := not_le.mp (fun h ↦ hn ⟨z, h, rfl⟩)
    change F z ∈ frontier (HalfWindow.chartHalfDisk F b) ↔ _
    rw [HalfWindow.chartHalfDisk_frontier hJ hFi]
    constructor
    · rintro ⟨q, hq, he⟩
      have hqz : q = z := hFi he
      subst q
      have hh : HalfWindow.height b z.1 = 0 := hq.2.2.resolve_left hz.ne
      apply (hFR z).mpr
      refine ⟨?_, hre.le⟩
      cases b <;> simpa [HalfWindow.height] using hh
    · intro hr
      have him := ((hFR z).mp hr).1
      refine ⟨z, ⟨hz.le, ?_, Or.inr ?_⟩, rfl⟩
      all_goals cases b <;> simp [HalfWindow.height, him]
  have hsourceE : D.raw.param '' Set.Icc (0 : unitInterval) c ⊆ frontier E := by
    intro y hy
    obtain ⟨z, hz, he⟩ := hsource hy
    have hr : y ∈ D.raw.carrier := by obtain ⟨u, _, rfl⟩ := hy; exact Set.mem_range_self u
    have him := ((hFR z).mp (he.symm ▸ hr)).1
    rw [HalfWindow.chartHalfDisk_frontier hJ hFi]
    refine ⟨z, ⟨hz.le, ?_, Or.inr ?_⟩, he⟩
    all_goals cases b <;> simp [HalfWindow.height, him]
  have hraw : (D.raw.carrier ∩ E) ∩ Set.univ ⊆ frontier E := by
    rintro y ⟨⟨hyr, hyE⟩, _⟩
    rw [P.closed.frontier_eq]
    exact ⟨hyE, fun hi ↦ Set.disjoint_left.mp hR hyr hi⟩
  exact InitialParent.prepend D ht hJ hS hA hne hc0 hct hc0 hc1 hcut B P
    (ray_neighborhood hJ F hFi) hcU hfront isOpen_univ (Set.subset_univ _) hsourceE
    hraw (hAfree.mono_right Set.inter_subset_left) ⟨ε, hε, fun u hu hεu ↦ hentry u hu hεu.le⟩

end Topo.MarkedSphere.ArcSurgerySideSplit.InitialEndpoint
