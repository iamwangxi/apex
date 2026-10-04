import Topo.ArcSurgeryConnectionSide

/-! Crossing rows constructed in the recognized disk side, not in a
preselected upper half-plane. All row crossings and their pairing are actual. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

def sideRowComplex (positive : Bool) (s : unitInterval) : ℂ :=
  (((s : ℝ) - 1 / 2) / 2 : ℝ) +
    ((if positive then 1 / 4 else -1 / 4 : ℝ) : ℂ) * Complex.I

theorem sideRowComplex_re (positive : Bool) (s : unitInterval) :
    (sideRowComplex positive s).re = ((s : ℝ) - 1 / 2) / 2 := by
  simp [sideRowComplex]

theorem sideRowComplex_im (positive : Bool) (s : unitInterval) :
    (sideRowComplex positive s).im = (if positive then 1 / 4 else -1 / 4 : ℝ) := by
  simp [sideRowComplex]

theorem sideRowComplex_norm (positive : Bool) (s : unitInterval) :
    ‖sideRowComplex positive s‖ ≤ 1 / 2 := by
  have hre : |((s : ℝ) - 1 / 2) / 2| ≤ 1 / 4 :=
    abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [sideRowComplex_re, sideRowComplex_im]
  cases positive <;> norm_num <;> linarith

def sideRowDisk (positive : Bool) : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨sideRowComplex positive s, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (sideRowComplex_norm positive s).trans (by norm_num)⟩, by
    apply Continuous.subtype_mk
    unfold sideRowComplex
    cases positive <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop⟩

theorem sideRowDisk_injective (positive : Bool) : Function.Injective (sideRowDisk positive) := by
  intro s t he
  have hre := congrArg (fun z : GenusTwo.Disk ↦ z.1.re) he
  change (sideRowComplex positive s).re = (sideRowComplex positive t).re at hre
  rw [sideRowComplex_re, sideRowComplex_re] at hre
  apply Subtype.ext
  linarith

theorem sideRowDisk_mem_half (positive : Bool) (s : unitInterval) :
    sideRowDisk positive s ∈ horizontalHalf positive := by
  refine ⟨(sideRowComplex_norm positive s).trans_lt (by norm_num), ?_⟩
  change (if positive then 0 < (sideRowComplex positive s).im
    else (sideRowComplex positive s).im < 0)
  rw [sideRowComplex_im]
  cases positive <;> norm_num

def sideChartRow (F : C(GenusTwo.Disk, Space)) (positive : Bool) : C(unitInterval, Space) :=
  F.comp (sideRowDisk positive)

structure SideTranslationPiece (a b : Arc) (x : Space) (O E : Set Space)
    extends TranslationPiece a b x O where
  inside_side : Set.range row ⊆ interior E

def sideTranslationPiece {E : Set Space} {a b : Arc} {x : Space} {O : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = x) (hFO : Set.range F ⊆ O)
    (hFm : Disjoint (Set.range F) marks)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0)
    (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (positive : Bool) (hi : F '' horizontalHalf positive ⊆ interior E) :
    SideTranslationPiece a b x O E := by
  let row := sideChartRow F positive
  let y := row mid
  have hrowF : Set.range row ⊆ Set.range F := by
    rintro p ⟨s, rfl⟩
    exact Set.mem_range_self (sideRowDisk positive s)
  have hrowm := hFm.mono_left hrowF
  have hrowI : Set.range row ⊆ interior E := by
    rintro p ⟨s, rfl⟩
    exact hi ⟨sideRowDisk positive s, sideRowDisk_mem_half positive s, rfl⟩
  have hrowa : Disjoint (Set.range row) a.1 := by
    apply Set.disjoint_left.mpr
    rintro p ⟨s, rfl⟩ hp
    have him := (hFa (sideRowDisk positive s)).mp hp
    change (sideRowComplex positive s).im = 0 at him
    rw [sideRowComplex_im] at him
    cases positive <;> norm_num at him
  have hcross : Set.range row ∩ b.interior = {y} := by
    apply Set.Subset.antisymm
    · rintro p ⟨⟨s, rfl⟩, hp⟩
      have hre := (hFb (sideRowDisk positive s)).mp hp.1
      change (sideRowComplex positive s).re = 0 at hre
      rw [sideRowComplex_re] at hre
      have hs : s = mid := Subtype.ext (by change (s : ℝ) = 1 / 2; linarith)
      subst s
      exact Set.mem_singleton _
    · rintro p rfl
      refine ⟨⟨mid, rfl⟩, (hFb _).mpr ?_, ?_⟩
      · change (sideRowComplex positive mid).re = 0
        rw [sideRowComplex_re]
        norm_num [mid]
      · exact fun hm ↦ Set.disjoint_left.mp hrowm (Set.mem_range_self mid) hm
  have hxa : x ∈ a.interior ∩ b.interior := by
    have hxm : x ∉ marks := fun hm ↦ Set.disjoint_left.mp hFm
      (hF0 ▸ Set.mem_range_self (⟨0, by simp⟩ : GenusTwo.Disk)) hm
    refine ⟨⟨?_, hxm⟩, ?_, hxm⟩
    · rw [← hF0]
      exact (hFa ⟨0, by simp⟩).mpr (by simp)
    · rw [← hF0]
      exact (hFb ⟨0, by simp⟩).mpr (by simp)
  let e : {p : Space // p ∈ Set.range row ∩ b.interior} ↪
      {p : Space // p ∈ a.interior ∩ b.interior} := {
    toFun _ := ⟨x, hxa⟩
    inj' := by
      intro p q _
      apply Subtype.ext
      have hp : p.1 = y := Set.mem_singleton_iff.mp (by rw [← hcross]; exact p.2)
      have hq : q.1 = y := Set.mem_singleton_iff.mp (by rw [← hcross]; exact q.2)
      exact hp.trans hq.symm }
  exact ⟨⟨row, hFi.comp (sideRowDisk_injective positive), hrowF.trans hFO,
    hrowm, hrowa, y, hcross, hxa, e, fun _ ↦ rfl⟩, hrowI⟩

theorem side_translation_of_chart (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {a b : Arc} {x : Space} {O : Set Space}
    (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = x) (hFO : Set.range F ⊆ O)
    (hFm : Disjoint (Set.range F) marks)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0)
    (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0) :
    Nonempty (SideTranslationPiece a b x O E) := by
  obtain ⟨positive, hi, _⟩ := exists_inside_half hJ P F hFi hfront
  exact ⟨sideTranslationPiece F hFi hF0 hFO hFm hFa hFb positive hi⟩

theorem exists_side_translation (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {a b : Arc} (hE : frontier E = a.1) {x : Space}
    (hx : CrossesAt a b x) {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    Nonempty (SideTranslationPiece a b x O E) := by
  obtain ⟨F, hi, h0, hFO, hm, ha, hb⟩ := exists_corner_disc hx hO hxO
  exact side_translation_of_chart hJ P F hi h0 hFO hm ha hb (by rw [hE]; exact ha)

theorem exists_side_translation_local (hJ : JordanSchoenflies) {E : Set Space}
    (P : DiskPatch E) {a b : Arc} {x : Space} (hx : CrossesAt a b x)
    {U O : Set Space} (hU : IsOpen U) (hxU : x ∈ U)
    (hboundary : frontier E ∩ U = a.1 ∩ U) (hO : IsOpen O) (hxO : x ∈ O) :
    Nonempty (SideTranslationPiece a b x O E) := by
  obtain ⟨F, hi, h0, hFOU, hm, ha, hb⟩ := exists_corner_disc hx (hO.inter hU) ⟨hxO, hxU⟩
  have hfront : ∀ z, F z ∈ frontier E ↔ z.1.im = 0 := by
    intro z
    have hzU := (hFOU (Set.mem_range_self z)).2
    constructor
    · intro hz
      exact (ha z).mp (((Set.ext_iff.mp hboundary (F z)).mp ⟨hz, hzU⟩).1)
    · intro hz
      exact (((Set.ext_iff.mp hboundary (F z)).mpr ⟨(ha z).mpr hz, hzU⟩).1)
  exact side_translation_of_chart hJ P F hi h0 (fun z hz ↦ (hFOU hz).1) hm ha hb hfront

end Topo.MarkedSphere.HatcherSurgery.Connection
