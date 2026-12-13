import Topo.ArcSurgeryHalfWindowAxis

/-! Explicit quarter-disk pieces for the non-loop disk-side construction.
All maps below live in the actual disk and sphere. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Quarter
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

def swapComplex (z : ℂ) : ℂ := Complex.I * star z

@[simp] theorem swapComplex_re (z : ℂ) : (swapComplex z).re = z.im := by
  simp [swapComplex]

@[simp] theorem swapComplex_im (z : ℂ) : (swapComplex z).im = z.re := by
  simp [swapComplex]

@[simp] theorem swapComplex_norm (z : ℂ) : ‖swapComplex z‖ = ‖z‖ := by
  simp [swapComplex]

theorem swapComplex_involutive : Function.Involutive swapComplex := by
  intro z
  apply Complex.ext <;> simp

def swapDisk : C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun z ↦ ⟨swapComplex z.1, by
      apply mem_closedBall_zero_iff.mpr
      rw [swapComplex_norm]
      exact mem_closedBall_zero_iff.mp z.2⟩, by
    apply Continuous.subtype_mk
    unfold swapComplex
    fun_prop⟩

@[simp] theorem swapDisk_re (z : GenusTwo.Disk) : (swapDisk z).1.re = z.1.im :=
  swapComplex_re z.1

@[simp] theorem swapDisk_im (z : GenusTwo.Disk) : (swapDisk z).1.im = z.1.re :=
  swapComplex_im z.1

@[simp] theorem swapDisk_norm (z : GenusTwo.Disk) : ‖(swapDisk z).1‖ = ‖z.1‖ :=
  swapComplex_norm z.1

@[simp] theorem swapDisk_swapDisk (z : GenusTwo.Disk) : swapDisk (swapDisk z) = z :=
  Subtype.ext (swapComplex_involutive z.1)

theorem swapDisk_injective : Function.Injective swapDisk :=
  (show Function.Involutive swapDisk from swapDisk_swapDisk).injective

def rightFold : C(GenusTwo.Disk, GenusTwo.Disk) :=
  swapDisk.comp (HalfWindow.foldDisk.comp swapDisk)

theorem rightFold_injective : Function.Injective rightFold :=
  swapDisk_injective.comp (HalfWindow.foldDisk_injective.comp swapDisk_injective)

@[simp] theorem rightFold_im (z : GenusTwo.Disk) : (rightFold z).1.im = z.1.im := by
  change (swapDisk (HalfWindow.foldDisk (swapDisk z))).1.im = _
  rw [swapDisk_im]
  change (HalfWindow.foldComplex (swapDisk z).1).re = _
  rw [HalfWindow.foldComplex_re, swapDisk_re]

theorem rightFold_range : Set.range rightFold = {z : GenusTwo.Disk | 0 ≤ z.1.re} := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    change 0 ≤ (swapDisk (HalfWindow.foldDisk (swapDisk w))).1.re
    rw [swapDisk_re]
    exact (HalfWindow.fold_bounds (swapDisk w)).2
  · intro z hz
    have hs : swapDisk z ∈ Set.range HalfWindow.foldDisk := by
      rw [HalfWindow.foldDisk_range]
      simpa using hz
    obtain ⟨w, hw⟩ := hs
    refine ⟨swapDisk w, ?_⟩
    change swapDisk (HalfWindow.foldDisk (swapDisk (swapDisk w))) = z
    rw [swapDisk_swapDisk, hw, swapDisk_swapDisk]

theorem rightFold_inside_iff (z : GenusTwo.Disk) :
    ‖z.1‖ < 1 ↔ ‖(rightFold z).1‖ < 1 ∧ 0 < (rightFold z).1.re := by
  have h := HalfWindow.foldDisk_inside_iff (swapDisk z)
  change ‖(swapDisk z).1‖ < 1 ↔
    ‖(HalfWindow.foldDisk (swapDisk z)).1‖ < 1 ∧
      0 < (HalfWindow.foldDisk (swapDisk z)).1.im at h
  change ‖z.1‖ < 1 ↔
    ‖(swapDisk (HalfWindow.foldDisk (swapDisk z))).1‖ < 1 ∧
      0 < (swapDisk (HalfWindow.foldDisk (swapDisk z))).1.re
  simpa using h

def quarterFold : C(GenusTwo.Disk, GenusTwo.Disk) := rightFold.comp HalfWindow.foldDisk

theorem quarterFold_injective : Function.Injective quarterFold :=
  rightFold_injective.comp HalfWindow.foldDisk_injective

def closedQuarter : Set GenusTwo.Disk := {z | 0 ≤ z.1.re ∧ 0 ≤ z.1.im}

theorem quarterFold_range : Set.range quarterFold = closedQuarter := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    constructor
    · have h : rightFold (HalfWindow.foldDisk w) ∈ Set.range rightFold :=
        Set.mem_range_self _
      rw [rightFold_range] at h
      exact h
    · change 0 ≤ (rightFold (HalfWindow.foldDisk w)).1.im
      rw [rightFold_im]
      exact (HalfWindow.fold_bounds w).2
  · rintro z ⟨hr, hi⟩
    obtain ⟨u, hu⟩ : z ∈ Set.range rightFold := rightFold_range ▸ hr
    have hui : u ∈ Set.range HalfWindow.foldDisk := by
      rw [HalfWindow.foldDisk_range]
      change 0 ≤ u.1.im
      rw [← rightFold_im u, hu]
      exact hi
    obtain ⟨w, hw⟩ := hui
    exact ⟨w, by change rightFold (HalfWindow.foldDisk w) = z; rw [hw, hu]⟩

theorem quarterFold_inside_iff (z : GenusTwo.Disk) :
    ‖z.1‖ < 1 ↔
      ‖(quarterFold z).1‖ < 1 ∧ 0 < (quarterFold z).1.re ∧ 0 < (quarterFold z).1.im := by
  rw [HalfWindow.foldDisk_inside_iff, rightFold_inside_iff]
  rw [← rightFold_im (HalfWindow.foldDisk z)]
  exact and_assoc

def embedding : C(GenusTwo.Disk, GenusTwo.Disk) :=
  (HalfWindow.scaledDisk true).comp quarterFold

theorem embedding_injective : Function.Injective embedding :=
  (HalfWindow.scaledDisk_injective true).comp quarterFold_injective

@[simp] theorem embedding_re (z : GenusTwo.Disk) :
    (embedding z).1.re = (quarterFold z).1.re / 2 := HalfWindow.scaledComplex_re true _

@[simp] theorem embedding_im (z : GenusTwo.Disk) :
    (embedding z).1.im = (quarterFold z).1.im / 2 :=
  HalfWindow.scaledComplex_height true _

@[simp] theorem embedding_norm (z : GenusTwo.Disk) :
    ‖(embedding z).1‖ = ‖(quarterFold z).1‖ / 2 := HalfWindow.scaledComplex_norm true _

def closedPiece : Set GenusTwo.Disk :=
  {z | ‖z.1‖ ≤ 1 / 2 ∧ 0 ≤ z.1.re ∧ 0 ≤ z.1.im}

def openPiece : Set GenusTwo.Disk :=
  {z | ‖z.1‖ < 1 / 2 ∧ 0 < z.1.re ∧ 0 < z.1.im}

theorem embedding_range : Set.range embedding = closedPiece := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    have hq : quarterFold w ∈ closedQuarter := quarterFold_range ▸ Set.mem_range_self w
    have hn := mem_closedBall_zero_iff.mp (quarterFold w).2
    change ‖(embedding w).1‖ ≤ 1 / 2 ∧ 0 ≤ (embedding w).1.re ∧ 0 ≤ (embedding w).1.im
    rw [embedding_norm, embedding_re, embedding_im]
    exact ⟨by linarith, by linarith [hq.1], by linarith [hq.2]⟩
  · rintro z ⟨hn, hr, hi⟩
    let u : GenusTwo.Disk := ⟨(2 : ℝ) • z.1, by
      apply mem_closedBall_zero_iff.mpr
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith⟩
    have hu : u ∈ closedQuarter := by
      change 0 ≤ ((2 : ℝ) • z.1).re ∧ 0 ≤ ((2 : ℝ) • z.1).im
      constructor
      · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr)
      · simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hi)
    obtain ⟨w, hw⟩ : u ∈ Set.range quarterFold := quarterFold_range ▸ hu
    refine ⟨w, ?_⟩
    change HalfWindow.scaledDisk true (quarterFold w) = z
    rw [hw]
    apply Subtype.ext
    change (1 / 2 : ℝ) • ((2 : ℝ) • z.1) = z.1
    simp

theorem embedding_inside_iff (z : GenusTwo.Disk) :
    ‖z.1‖ < 1 ↔ embedding z ∈ openPiece := by
  rw [quarterFold_inside_iff]
  change _ ↔ ‖(embedding z).1‖ < 1 / 2 ∧ 0 < (embedding z).1.re ∧ 0 < (embedding z).1.im
  rw [embedding_norm, embedding_re, embedding_im]
  constructor <;> rintro ⟨hn, hr, hi⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem embedding_inside_image : embedding '' SurfaceCurves.diskInterior = openPiece := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact (embedding_inside_iff w).mp hw
  · rintro z ⟨hn, hr, hi⟩
    obtain ⟨w, hw⟩ : z ∈ Set.range embedding := embedding_range ▸ ⟨hn.le, hr.le, hi.le⟩
    exact ⟨w, (embedding_inside_iff w).mpr (hw.symm ▸ (show z ∈ openPiece from ⟨hn, hr, hi⟩)), hw⟩

def chart (F : C(GenusTwo.Disk, Space)) : C(GenusTwo.Disk, Space) := F.comp embedding

def disk (F : C(GenusTwo.Disk, Space)) : Set Space := Set.range (chart F)

theorem disk_carrier (F : C(GenusTwo.Disk, Space)) : disk F = F '' closedPiece := by
  rw [disk, chart, ContinuousMap.coe_comp, Set.range_comp, embedding_range]

theorem disk_patch (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) : Nonempty (DiskPatch (disk F)) :=
  (diskPatch_of_embedding hJ (chart F) (hFi.comp embedding_injective)).1

theorem disk_inside (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) : interior (disk F) = F '' openPiece := by
  have h := (diskPatch_of_embedding hJ (chart F) (hFi.comp embedding_injective)).2.1
  rw [chart, ContinuousMap.coe_comp, Set.image_comp, embedding_inside_image] at h
  exact h

def rim : Set GenusTwo.Disk := closedPiece \ openPiece

theorem disk_frontier (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) : frontier (disk F) = F '' rim := by
  have hc : IsClosed (disk F) :=
    ((chart F).continuous.isClosedEmbedding (hFi.comp embedding_injective)).isClosed_range
  rw [hc.frontier_eq, disk_inside hJ hFi, disk_carrier, ← Set.image_sdiff hFi]
  rfl

theorem center_frontier (hJ : JordanSchoenflies) {F : C(GenusTwo.Disk, Space)}
    (hFi : Function.Injective F) : F ⟨0, by simp⟩ ∈ frontier (disk F) := by
  rw [disk_frontier hJ hFi]
  refine ⟨⟨0, by simp⟩, ?_, rfl⟩
  norm_num [rim, closedPiece, openPiece]

theorem horizontal_vertical_frontier (hJ : JordanSchoenflies)
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    {z : GenusTwo.Disk} (hz : z ∈ closedPiece) (ha : z.1.im = 0 ∨ z.1.re = 0) :
    F z ∈ frontier (disk F) := by
  rw [disk_frontier hJ hFi]
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  intro hi
  rcases ha with ha | ha
  · exact hi.2.2.ne' ha
  · exact hi.2.1.ne' ha

theorem disk_old_free (hJ : JordanSchoenflies) {a : ProperArc}
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.carrier ↔ z.1.im = 0) :
    Disjoint a.toArc.interior (interior (disk F)) := by
  rw [disk_inside hJ hFi]
  apply Set.disjoint_left.mpr
  rintro x hx ⟨z, hz, rfl⟩
  exact hz.2.2.ne' ((hFa z).mp hx.1)

end Topo.MarkedSphere.ArcSurgeryTaskSide.Quarter
