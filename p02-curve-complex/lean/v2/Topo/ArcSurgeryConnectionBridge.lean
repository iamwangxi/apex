import Topo.ArcSurgeryConnectionLine

/-! A single embedded crossing bridge, built from two beta-free connectors
and one translated row in the same disk side. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

structure DiskBridge (positive : Bool) (p q : GenusTwo.Disk) where
  curve : C(unitInterval, GenusTwo.Disk)
  injective : Function.Injective curve
  start : curve 0 = p
  finish : curve 1 = q
  range_exact : Set.range curve =
    (Set.range (diskLine p (sideRowDisk positive 0)) ∪ Set.range (sideRowDisk positive)) ∪
      Set.range (diskLine (sideRowDisk positive 1) q)
  in_half : Set.range curve ⊆ horizontalHalf positive
  crossing_exact : {z ∈ Set.range curve | z.1.re = 0} = {sideRowDisk positive mid}

theorem exists_diskBridge (positive : Bool) (p q : GenusTwo.Disk)
    (hp : Attachment positive false p) (hq : Attachment positive true q) :
    Nonempty (DiskBridge positive p q) := by
  let l := diskLine p (sideRowDisk positive 0)
  let r := diskLine (sideRowDisk positive 1) q
  let row := sideRowDisk positive
  have hlne : p ≠ sideRowDisk positive 0 := by
    intro he
    have hh := hp.2.2.1
    rw [he, sideRow_height] at hh
    exact hh.false
  have hrne : sideRowDisk positive 1 ≠ q := by
    intro he
    have hh := hq.2.2.1
    rw [← he, sideRow_height] at hh
    exact hh.false
  have hli : Function.Injective l := diskLine_injective hlne
  have hri : Function.Injective r := diskLine_injective hrne
  have hrowi : Function.Injective row := sideRowDisk_injective positive
  have hrowL : (sideRowDisk positive 0).1.re < 0 := by
    change (sideRowComplex positive 0).re < 0
    rw [sideRowComplex_re]
    norm_num
  have hrowR : 0 < (sideRowDisk positive 1).1.re := by
    change 0 < (sideRowComplex positive 1).re
    rw [sideRowComplex_re]
    norm_num
  have hlre : ∀ s, (l s).1.re < 0 := fun s ↦ diskLine_re_neg hp.2.2.2 hrowL s
  have hrre : ∀ s, 0 < (r s).1.re := fun s ↦ diskLine_re_pos hrowR hq.2.2.2 s
  have hlr : Disjoint (Set.range l) (Set.range r) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨s, hs⟩ ⟨t, ht⟩
    have he := congrArg (fun w : GenusTwo.Disk ↦ w.1.re) (hs.trans ht.symm)
    linarith [hlre s, hrre t]
  have hleftrow : Set.range l ∩ Set.range row = {l 1} := by
    simpa only [l, row, diskLine_one] using left_connector_meets_row positive hp.2.2.1
  obtain ⟨k, hki, hk0, hk1, hkr⟩ := concat_arc hli hrowi
    (by simp only [l, row, diskLine_one]) hleftrow
  have hkr' : Set.range k ∩ Set.range r = {k 1} := by
    rw [hkr, hk1]
    apply Set.Subset.antisymm
    · rintro z ⟨hz | hz, hzr⟩
      · exact False.elim (Set.disjoint_left.mp hlr hz hzr)
      · have he : Set.range row ∩ Set.range r = {row 1} :=
          right_connector_meets_row positive hq.2.2.1
        exact he ▸ ⟨hz, hzr⟩
    · rintro z rfl
      exact ⟨Or.inr ⟨1, rfl⟩, ⟨0, diskLine_zero _ _⟩⟩
  obtain ⟨g, hgi, hg0, hg1, hgr⟩ := concat_arc hki hri
    (hk1.trans (diskLine_zero _ _).symm) hkr'
  have hrange : Set.range g = (Set.range l ∪ Set.range row) ∪ Set.range r := by
    rw [hgr, hkr]
  have hln : ∀ s, ‖(l s).1‖ < 1 := fun s ↦ diskLine_inside hp.1
    ((sideRowComplex_norm positive 0).trans_lt (by norm_num)) s
  have hrn : ∀ s, ‖(r s).1‖ < 1 := fun s ↦ diskLine_inside
    ((sideRowComplex_norm positive 1).trans_lt (by norm_num)) hq.1 s
  have hlh : ∀ s, 0 < sideHeight positive (l s) := fun s ↦ diskLine_height_pos positive
    hp.2.1 (by rw [sideRow_height]; norm_num) s
  have hrh : ∀ s, 0 < sideHeight positive (r s) := fun s ↦ diskLine_height_pos positive
    (by rw [sideRow_height]; norm_num) hq.2.1 s
  have hhalf : Set.range g ⊆ horizontalHalf positive := by
    intro z hz
    rw [hrange] at hz
    rcases hz with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · refine ⟨hln s, ?_⟩
      have hh := hlh s
      cases positive <;> simp only [sideHeight, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
      · linarith
      · exact hh
    · exact sideRowDisk_mem_half positive s
    · refine ⟨hrn s, ?_⟩
      have hh := hrh s
      cases positive <;> simp only [sideHeight, Bool.false_eq_true, ite_false, ite_true] at hh ⊢
      · linarith
      · exact hh
  have hcross : {z ∈ Set.range g | z.1.re = 0} = {row mid} := by
    apply Set.Subset.antisymm
    · rintro z ⟨hz, hzre⟩
      rw [hrange] at hz
      rcases hz with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
      · exact False.elim ((hlre s).ne hzre)
      · have hs : s = mid := by
          change (sideRowComplex positive s).re = 0 at hzre
          rw [sideRowComplex_re] at hzre
          apply Subtype.ext
          change (s : ℝ) = 1 / 2
          linarith
        exact Set.mem_singleton_iff.mpr (hs ▸ rfl)
      · exact False.elim ((hrre s).ne' hzre)
    · rintro z rfl
      refine ⟨?_, ?_⟩
      · rw [hrange]
        exact Or.inl (Or.inr ⟨mid, rfl⟩)
      · change (sideRowComplex positive mid).re = 0
        rw [sideRowComplex_re]
        norm_num [mid]
  exact ⟨⟨g, hgi, hg0.trans (hk0.trans (diskLine_zero _ _)),
    hg1.trans (diskLine_one _ _), hrange, hhalf, hcross⟩⟩

structure CrossingBridge (a b : Arc) (E O : Set Space) (p q : Space) where
  curve : C(unitInterval, Space)
  injective : Function.Injective curve
  start : curve 0 = p
  finish : curve 1 = q
  inside_side : Set.range curve ⊆ interior E
  in_neighborhood : Set.range curve ⊆ O
  no_marks : Disjoint (Set.range curve) marks
  misses_old : Disjoint (Set.range curve) a.1
  newPoint : Space
  crossing_exact : Set.range curve ∩ b.interior = {newPoint}

def crossingBridge {E O : Set Space} {a b : Arc}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F) (hFO : Set.range F ⊆ O)
    (hFm : Disjoint (Set.range F) marks)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (positive : Bool) (hi : F '' horizontalHalf positive ⊆ interior E)
    (p q : GenusTwo.Disk) (G : DiskBridge positive p q) :
    CrossingBridge a b E O (F p) (F q) := by
  let g := F.comp G.curve
  have hsub : Set.range g ⊆ Set.range F := by
    rintro x ⟨s, rfl⟩
    exact Set.mem_range_self (G.curve s)
  have hhalf := G.in_half
  have hgm := hFm.mono_left hsub
  have hga : Disjoint (Set.range g) a.1 := by
    apply Set.disjoint_left.mpr
    rintro x ⟨s, rfl⟩ hx
    have hhz := (hhalf (Set.mem_range_self s)).2
    have him := (hFa (G.curve s)).mp hx
    cases positive <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, him, lt_self_iff_false] at hhz
  have hcross : Set.range g ∩ b.interior = {F (sideRowDisk positive mid)} := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨s, rfl⟩, hx⟩
      have hre := (hFb (G.curve s)).mp hx.1
      have he : G.curve s = sideRowDisk positive mid := Set.mem_singleton_iff.mp
        (G.crossing_exact ▸ (show G.curve s ∈ {z ∈ Set.range G.curve | z.1.re = 0} from
          ⟨Set.mem_range_self s, hre⟩))
      exact Set.mem_singleton_iff.mpr (congrArg F he)
    · rintro x rfl
      have hz : sideRowDisk positive mid ∈ {z ∈ Set.range G.curve | z.1.re = 0} :=
        G.crossing_exact.symm ▸ Set.mem_singleton _
      obtain ⟨s, hs⟩ := hz.1
      refine ⟨⟨s, congrArg F hs⟩, (hFb _).mpr hz.2, ?_⟩
      exact fun hm ↦ Set.disjoint_left.mp hFm (Set.mem_range_self _) hm
  exact ⟨g, hFi.comp G.injective, congrArg F G.start, congrArg F G.finish,
    fun x ⟨s, hs⟩ ↦ hs ▸ hi ⟨G.curve s, G.in_half (Set.mem_range_self s), rfl⟩,
    hsub.trans hFO, hgm, hga, F (sideRowDisk positive mid), hcross⟩

theorem crossingBridge_of_chart {E O : Set Space} {a b : Arc}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F) (hFO : Set.range F ⊆ O)
    (hFm : Disjoint (Set.range F) marks)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (positive : Bool) (hi : F '' horizontalHalf positive ⊆ interior E)
    (p q : GenusTwo.Disk) (hp : Attachment positive false p) (hq : Attachment positive true q) :
    Nonempty (CrossingBridge a b E O (F p) (F q)) := by
  obtain ⟨G⟩ := exists_diskBridge positive p q hp hq
  exact ⟨crossingBridge F hFi hFO hFm hFa hFb positive hi p q G⟩

end Topo.MarkedSphere.HatcherSurgery.Connection
