import Topo.PLBigonSurgeryPacArcs
import Topo.PLBigonSurgeryCornerStructure

/-!
# The three-quarter corner disk

For a round corner chart `F` in which the bigon disk occupies exactly the closed first quadrant,
the complementary three-quarter disk `K = closure (F '' P)` is a closed disk patch whose frontier is
the corner arc `F ∘ cornerC` together with the outer arc `F ∘ outerC`.  It meets the bigon disk
exactly in the corner arc.  Only the frozen Jordan--Schoenflies input is used.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- A point of the closed unit disk from a complex number of norm at most one. -/
def dpt (z : ℂ) (h : ‖z‖ ≤ 1) : GenusTwo.Disk :=
  ⟨z, by simpa only [Metric.mem_closedBall, dist_zero_right] using h⟩

def cornerPt (τ : unitInterval) : GenusTwo.Disk :=
  dpt (cornerC τ) ((cornerC_norm_le τ).trans pmR_lt_one.le)

def outerPt (τ : unitInterval) : GenusTwo.Disk :=
  dpt (outerC τ) (by rw [outerC_norm]; exact pmR_lt_one.le)

theorem cornerPt_continuous : Continuous cornerPt := Continuous.subtype_mk cornerC_continuous _

theorem outerPt_continuous : Continuous outerPt := Continuous.subtype_mk outerC_continuous _

theorem cornerPt_val (τ : unitInterval) : (cornerPt τ).1 = cornerC τ := rfl

theorem outerPt_val (τ : unitInterval) : (outerPt τ).1 = outerC τ := rfl

def cornerArc (F : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) :=
  ⟨fun τ ↦ F (cornerPt τ), F.continuous.comp cornerPt_continuous⟩

def outerArc (F : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) :=
  ⟨fun τ ↦ F (outerPt τ), F.continuous.comp outerPt_continuous⟩

/-- The open three-quarter disk and its closed counterpart, in disk coordinates. -/
def pacRegion : Set GenusTwo.Disk := {w | ‖w.1‖ < pmR ∧ ¬(0 ≤ w.1.re ∧ 0 ≤ w.1.im)}

def pacClosed : Set GenusTwo.Disk := {w | ‖w.1‖ ≤ pmR ∧ ¬(0 < w.1.re ∧ 0 < w.1.im)}

theorem pacRegion_isOpen : IsOpen pacRegion := by
  have h : pacRegion = {w : GenusTwo.Disk | ‖w.1‖ < pmR} ∩
      ({w : GenusTwo.Disk | w.1.re < 0} ∪ {w : GenusTwo.Disk | w.1.im < 0}) := by
    ext w
    simp only [pacRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, not_and_or, not_le]
  rw [h]
  exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
    ((isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
      (isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const))

theorem pacRegion_subset_interior : pacRegion ⊆ SurfaceCurves.diskInterior :=
  fun _ hw ↦ hw.1.trans pmR_lt_one

theorem pacClosed_isClosed : IsClosed pacClosed := by
  have h : pacClosed = {w : GenusTwo.Disk | ‖w.1‖ ≤ pmR} ∩
      ({w : GenusTwo.Disk | w.1.re ≤ 0} ∪ {w : GenusTwo.Disk | w.1.im ≤ 0}) := by
    ext w
    simp only [pacClosed, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_union, not_and_or, not_lt]
  rw [h]
  exact (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).inter
    ((isClosed_le (Complex.continuous_re.comp continuous_subtype_val) continuous_const).union
      (isClosed_le (Complex.continuous_im.comp continuous_subtype_val) continuous_const))

theorem pacRegion_subset_closed : pacRegion ⊆ pacClosed := by
  rintro w ⟨hn, hp⟩
  refine ⟨hn.le, ?_⟩
  rintro ⟨h1, h2⟩
  exact hp ⟨h1.le, h2.le⟩

/-- A point in the open three-quarter disk. -/
def pacPoint : GenusTwo.Disk :=
  dpt ⟨-(pmR / 4), -(pmR / 4)⟩ (by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have := pmR_pos
    have := pmR_lt_one
    simp only [abs_neg, abs_of_pos (by linarith : 0 < pmR / 4)]
    linarith)

theorem pacPoint_mem : pacPoint ∈ pacRegion := by
  have hp := pmR_pos
  refine ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
    change |-(pmR / 4)| + |-(pmR / 4)| < pmR
    simp only [abs_neg, abs_of_pos (by linarith : 0 < pmR / 4)]
    linarith
  · rintro ⟨h1, _⟩
    change 0 ≤ -(pmR / 4) at h1
    linarith

theorem pacRegion_isPreconnected : IsPreconnected pacRegion := by
  have hA : IsPreconnected {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.re < 0} := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have : Subtype.val '' {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.re < 0} =
        Metric.ball (0 : ℂ) pmR ∩ {z : ℂ | z.re < 0} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨mem_ball_zero_iff.mpr hw.1, hw.2⟩
      · rintro ⟨hz, hr⟩
        refine ⟨⟨z, ?_⟩, ⟨mem_ball_zero_iff.mp hz, hr⟩, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (mem_ball_zero_iff.mp hz).le.trans pmR_lt_one.le
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_re_lt 0)).isPreconnected
  have hB : IsPreconnected {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.im < 0} := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    have : Subtype.val '' {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.im < 0} =
        Metric.ball (0 : ℂ) pmR ∩ {z : ℂ | z.im < 0} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨mem_ball_zero_iff.mpr hw.1, hw.2⟩
      · rintro ⟨hz, hr⟩
        refine ⟨⟨z, ?_⟩, ⟨mem_ball_zero_iff.mp hz, hr⟩, rfl⟩
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          (mem_ball_zero_iff.mp hz).le.trans pmR_lt_one.le
    rw [this]
    exact ((convex_ball _ _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hunion : pacRegion = {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.re < 0} ∪
      {w : GenusTwo.Disk | ‖w.1‖ < pmR ∧ w.1.im < 0} := by
    ext w
    simp only [pacRegion, Set.mem_ofPred_eq, Set.mem_union, not_and_or, not_le]
    tauto
  rw [hunion]
  have hp := pmR_pos
  refine hA.union pacPoint ⟨?_, ?_⟩ ⟨?_, ?_⟩ hB
  · exact pacPoint_mem.1
  · change -(pmR / 4) < 0
    linarith
  · exact pacPoint_mem.1
  · change -(pmR / 4) < 0
    linarith

/-- The three-quarter corner disk of a corner chart in which the bigon disk is the first quadrant. -/
theorem exists_threeQuarterDisk (hJ : JordanSchoenflies) {a b : Arc} (W : EmptyBigon a b)
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hW : ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 → (F z ∈ W.carrier ↔ 0 ≤ z.1.re ∧ 0 ≤ z.1.im)) :
    Nonempty (DiskPatch (closure (F '' pacRegion))) ∧
      interior (closure (F '' pacRegion)) = F '' pacRegion ∧
      frontier (closure (F '' pacRegion)) = Set.range (cornerArc F) ∪ Set.range (outerArc F) ∧
      closure (F '' pacRegion) ∩ W.carrier = Set.range (cornerArc F) ∧
      Function.Injective (cornerArc F) ∧ Function.Injective (outerArc F) ∧
      cornerArc F 0 = outerArc F 0 ∧ cornerArc F 1 = outerArc F 1 ∧
      Set.range (cornerArc F) ∩ Set.range (outerArc F) = {cornerArc F 0, cornerArc F 1} := by
  have hcorner_inj : Function.Injective (cornerArc F) := by
    intro τ σ h
    exact cornerC_injective (congrArg Subtype.val (hFi h))
  have houter_inj : Function.Injective (outerArc F) := by
    intro τ σ h
    exact outerC_injective (congrArg Subtype.val (hFi h))
  have h0 : cornerArc F 0 = outerArc F 0 := by
    change F (cornerPt 0) = F (outerPt 0)
    congr 1
    exact Subtype.ext (cornerC_zero.trans outerC_zero.symm)
  have h1 : cornerArc F 1 = outerArc F 1 := by
    change F (cornerPt 1) = F (outerPt 1)
    congr 1
    exact Subtype.ext (cornerC_one.trans outerC_one.symm)
  have hm : Set.range (cornerArc F) ∩ Set.range (outerArc F) = {cornerArc F 0, cornerArc F 1} := by
    apply Set.Subset.antisymm
    · rintro x ⟨⟨τ, rfl⟩, ⟨σ, hσ⟩⟩
      have hpt : cornerPt τ = outerPt σ := (hFi hσ).symm
      rcases corner_outer_meet (congrArg Subtype.val hpt) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro x (rfl | rfl)
      · exact ⟨⟨0, rfl⟩, ⟨0, h0.symm⟩⟩
      · exact ⟨⟨1, rfl⟩, ⟨1, h1.symm⟩⟩
  have hdis : Disjoint (F '' pacRegion) (Set.range (cornerArc F) ∪ Set.range (outerArc F)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ (⟨τ, hτ⟩ | ⟨σ, hσ⟩)
    · have hwc : w = cornerPt τ := (hFi hτ).symm
      apply hw.2
      rw [hwc]
      exact ⟨cornerC_re_nonneg τ, cornerC_im_nonneg τ⟩
    · have hwo : w = outerPt σ := (hFi hσ).symm
      have h := hw.1
      rw [hwo] at h
      change ‖outerC σ‖ < pmR at h
      rw [outerC_norm] at h
      exact lt_irrefl _ h
  have hemb := F.continuous.isClosedEmbedding hFi
  have hcl : closure (F '' pacRegion) ⊆
      F '' pacRegion ∪ (Set.range (cornerArc F) ∪ Set.range (outerArc F)) := by
    rw [hemb.closure_image_eq]
    rintro _ ⟨w, hw, rfl⟩
    have hwCl : w ∈ pacClosed := closure_minimal pacRegion_subset_closed pacClosed_isClosed hw
    by_cases hP : w ∈ pacRegion
    · exact Or.inl ⟨w, hP, rfl⟩
    · right
      obtain ⟨hwn, hwq⟩ := hwCl
      by_cases hnorm : ‖w.1‖ < pmR
      · have hnn : 0 ≤ w.1.re ∧ 0 ≤ w.1.im := by
          by_contra hcon
          exact hP ⟨hnorm, hcon⟩
        have hre0 : w.1.re = 0 ∨ w.1.im = 0 := by
          by_contra hcon
          push Not at hcon
          exact hwq ⟨lt_of_le_of_ne hnn.1 (Ne.symm hcon.1), lt_of_le_of_ne hnn.2 (Ne.symm hcon.2)⟩
        obtain ⟨τ, hτ⟩ := exists_cornerC hwn hnn.1 hnn.2 hre0
        left
        refine ⟨τ, ?_⟩
        change F (cornerPt τ) = F w
        congr 1
        exact Subtype.ext hτ
      · have hnorm' : ‖w.1‖ = pmR := le_antisymm hwn (not_lt.mp hnorm)
        obtain ⟨σ, hσ⟩ := exists_outerC hnorm' hwq
        right
        refine ⟨σ, ?_⟩
        change F (outerPt σ) = F w
        congr 1
        exact Subtype.ext hσ
  obtain ⟨hP, hint, hfr⟩ := diskPatch_of_region' hJ hcorner_inj houter_inj h0 h1 hm
    (corner_image_open hJ hFi pacRegion_isOpen pacRegion_subset_interior)
    ⟨⟨F pacPoint, ⟨pacPoint, pacPoint_mem, rfl⟩⟩,
      pacRegion_isPreconnected.image F F.continuous.continuousOn⟩ hdis hcl
  have hKW : closure (F '' pacRegion) ∩ W.carrier = Set.range (cornerArc F) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxK, hxW⟩
      rw [hemb.closure_image_eq] at hxK
      obtain ⟨w, hw, rfl⟩ := hxK
      obtain ⟨hwn, hwq⟩ := closure_minimal pacRegion_subset_closed pacClosed_isClosed hw
      have hnn := (hW w (hwn.trans_lt pmR_lt_one)).mp hxW
      have hre0 : w.1.re = 0 ∨ w.1.im = 0 := by
        by_contra hcon
        push Not at hcon
        exact hwq ⟨lt_of_le_of_ne hnn.1 (Ne.symm hcon.1), lt_of_le_of_ne hnn.2 (Ne.symm hcon.2)⟩
      obtain ⟨τ, hτ⟩ := exists_cornerC hwn hnn.1 hnn.2 hre0
      refine ⟨τ, ?_⟩
      change F (cornerPt τ) = F w
      congr 1
      exact Subtype.ext hτ
    · rintro x ⟨τ, rfl⟩
      refine ⟨?_, ?_⟩
      · have : cornerArc F τ ∈ frontier (closure (F '' pacRegion)) := by
          rw [hfr]
          exact Or.inl ⟨τ, rfl⟩
        exact isClosed_closure.frontier_subset this
      · exact (hW (cornerPt τ) ((cornerC_norm_le τ).trans_lt pmR_lt_one)).mpr
          ⟨cornerC_re_nonneg τ, cornerC_im_nonneg τ⟩
  exact ⟨hP, hint, hfr, hKW, hcorner_inj, houter_inj, h0, h1, hm⟩

end Topo.PLBigonSurgery
