import Topo.HatcherSurgeryLocalElbow
import Topo.RibbonExamples
import Topo.ConeRelative

/-! Concrete orthogonal base and disjoint candidate on the actual marked sphere. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Concrete
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition

def betaVector (t : unitInterval) : Three :=
  (1 - (t : ℝ)) • PiLp.single 2 1 1 + (t : ℝ) • PiLp.single 2 2 1

@[simp] theorem betaVector_coord1 (t : unitInterval) : betaVector t 1 = 1 - (t : ℝ) := by
  simp [betaVector]

@[simp] theorem betaVector_coord2 (t : unitInterval) : betaVector t 2 = (t : ℝ) := by
  simp [betaVector]

theorem betaVector_nonzero (t : unitInterval) : betaVector t ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : Three ↦ x 1) h
  have h1 := congrArg (fun x : Three ↦ x 2) h
  change betaVector t 1 = 0 at h0
  change betaVector t 2 = 0 at h1
  rw [betaVector_coord1] at h0
  rw [betaVector_coord2] at h1
  linarith

def betaParam (t : unitInterval) : Space :=
  ⟨‖betaVector t‖⁻¹ • betaVector t, by
    have hn := norm_ne_zero_iff.mpr (betaVector_nonzero t)
    simp [norm_smul, inv_mul_cancel₀ hn]⟩

theorem betaParam_continuous : Continuous betaParam := by
  apply Continuous.subtype_mk
  have hv : Continuous betaVector := by unfold betaVector; fun_prop
  exact (hv.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr (betaVector_nonzero t)).smul hv

theorem betaParam_injective : Function.Injective betaParam := by
  intro t s h
  have hv := congrArg Subtype.val h
  have h0 := congrArg (fun x : Three ↦ x 1) hv
  have h1 := congrArg (fun x : Three ↦ x 2) hv
  change (‖betaVector t‖⁻¹ • betaVector t) 1 =
    (‖betaVector s‖⁻¹ • betaVector s) 1 at h0
  change (‖betaVector t‖⁻¹ • betaVector t) 2 =
    (‖betaVector s‖⁻¹ • betaVector s) 2 at h1
  simp only [PiLp.smul_apply, betaVector_coord1, betaVector_coord2,
    smul_eq_mul] at h0 h1
  have hn : ‖betaVector t‖⁻¹ = ‖betaVector s‖⁻¹ := by nlinarith [h0, h1]
  rw [← hn] at h1
  apply Subtype.ext
  exact mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr (betaVector_nonzero t))) h1

def betaWitness : SegmentWitness (Set.range betaParam) where
  first := 1
  last := 2
  distinct := by decide
  param := betaParam
  continuous := betaParam_continuous
  injective := betaParam_injective
  image := rfl
  start := by
    apply Subtype.ext
    norm_num [betaParam, betaVector, mark, markVector, PiLp.norm_single]
  finish := by
    apply Subtype.ext
    norm_num [betaParam, betaVector, mark, markVector, PiLp.norm_single]
  avoids t h0 h1 := by
    have ht0 : 0 < (t : ℝ) := by
      have hn : (t : ℝ) ≠ 0 := fun h ↦ h0 (Subtype.ext h)
      exact lt_of_le_of_ne t.2.1 (Ne.symm hn)
    have ht1 : (t : ℝ) < 1 := by
      have hn : (t : ℝ) ≠ 1 := fun h ↦ h1 (Subtype.ext h)
      exact lt_of_le_of_ne t.2.2 hn
    have hn : 0 < ‖betaVector t‖⁻¹ := inv_pos.mpr
      (norm_pos_iff.mpr (betaVector_nonzero t))
    rintro ⟨i, hi⟩
    have hv := congrArg Subtype.val hi
    have hc0 := congrArg (fun x : Three ↦ x 1) hv
    have hc1 := congrArg (fun x : Three ↦ x 2) hv
    have hp0 : 0 < (betaParam t).1 1 := by
      change 0 < ‖betaVector t‖⁻¹ * betaVector t 1
      rw [betaVector_coord1]
      exact mul_pos hn (sub_pos.mpr ht1)
    have hp1 : 0 < (betaParam t).1 2 := by
      change 0 < ‖betaVector t‖⁻¹ * betaVector t 2
      rw [betaVector_coord2]
      exact mul_pos hn ht0
    fin_cases i <;>
      norm_num [mark, markVector, PiLp.single_apply] at hc0 hc1 <;> linarith

def betaArc : Arc := ⟨Set.range betaParam, Or.inl ⟨betaWitness⟩⟩

theorem beta_ends : betaArc.ends = {1, 2} := betaWitness.endpoints

def base (c2b : ArcNonseparation) : EssentialArc :=
  ⟨betaArc, nonloop_essential (arcNonseparation_to_sphere c2b) betaArc
    (betaArc.nonloop_iff_segment.mpr ⟨betaWitness⟩)⟩

def old (c2a : JordanSchoenflies) : EssentialArc :=
  ⟨Topo.RealRibbon.Examples.loopArc, Topo.RealRibbon.Examples.loop_essential c2a⟩

def candidate (c2b : ArcNonseparation) : EssentialArc := FiniteSurgeryChain.baseArc c2b

theorem beta_coordinate0 (t : unitInterval) : (betaParam t).1 0 = 0 := by
  simp [betaParam, betaVector]

theorem parameter_ne_endpoints {Z : Set Space} (w : SegmentWitness Z)
    {t : unitInterval} (hm : w.param t ∉ marks) : t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro h
    exact hm (by rw [h, w.start]; exact Set.mem_range_self _)
  · intro h
    exact hm (by rw [h, w.finish]; exact Set.mem_range_self _)

theorem quarter_coordinate0_pos {t : unitInterval} (ht : t ≠ 1) :
    0 < (quarterParam t).1 0 := by
  change 0 < ‖quarterVector t‖⁻¹ * quarterVector t 0
  rw [quarterVector_coord0]
  have hp : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht (Subtype.ext h))
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (quarterVector_nonzero t)))
    (sub_pos.mpr hp)

theorem candidate_disjoint_base (c2b : ArcNonseparation) :
    Disjoint (candidate c2b).1.interior (base c2b).1.interior := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨t, rfl⟩, hm⟩ ⟨⟨s, hs⟩, _⟩
  have ht := (parameter_ne_endpoints quarterWitness hm).2
  have h0 := congrArg (fun x : Space ↦ x.1 0) hs
  rw [beta_coordinate0] at h0
  exact (quarter_coordinate0_pos ht).ne' h0.symm

theorem quarter_height_pos {t : unitInterval} (ht : t ≠ 0) :
    0 < Topo.RealRibbon.Examples.height (quarterParam t) := by
  have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm
    (fun h ↦ ht (Subtype.ext h)))
  have hn : 0 < ‖quarterVector t‖ := norm_pos_iff.mpr (quarterVector_nonzero t)
  have hs : ‖quarterVector t‖ ^ 2 = (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [quarterVector, Fin.sum_univ_succ, PiLp.single_apply]
  have hlt : 3 * ‖quarterVector t‖ < 3 + (t : ℝ) := by
    nlinarith [t.2.2, mul_pos hp (show 0 < 24 - 17 * (t : ℝ) by linarith [t.2.2])]
  have hi : 3 < ‖quarterVector t‖⁻¹ * (3 + (t : ℝ)) := by
    rw [inv_mul_eq_div]
    exact (lt_div_iff₀ hn).mpr (by linarith)
  change 0 < 3 * (‖quarterVector t‖⁻¹ * quarterVector t 0) +
    4 * (‖quarterVector t‖⁻¹ * quarterVector t 1) - 3
  rw [quarterVector_coord0, quarterVector_coord1]
  nlinarith

theorem candidate_disjoint_old (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    Disjoint (candidate c2b).1.interior (old c2a).1.interior := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨t, rfl⟩, hm⟩ ⟨⟨z, hz⟩, _⟩
  have ht := (parameter_ne_endpoints quarterWitness hm).1
  have he := congrArg Topo.RealRibbon.Examples.height hz
  rw [Topo.RealRibbon.Examples.height_loopParam] at he
  exact (quarter_height_pos ht).ne' he.symm

theorem candidate_rank_zero (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (c2b : ArcNonseparation) :
    crossingRank ht hg (base c2b) (classOf (candidate c2b)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  have hd := candidate_disjoint_base c2b
  have hf := FiniteCrossings.of_disjoint hd
  exact (crossingRank_le ht hg (base c2b) _ ⟨candidate c2b, rfl, hf, rfl⟩).trans_eq
    ((crossingCount_eq_zero_iff hf).mpr hd)

theorem old_ne_base (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    classOf (old c2a) ≠ classOf (base c2b) := by
  intro h
  have he := congrArg Vertex.ends h
  change Topo.RealRibbon.Examples.loopArc.ends = betaArc.ends at he
  rw [Topo.RealRibbon.Examples.loop_ends, beta_ends] at he
  have hm : (0 : Mark) ∈ ({1, 2} : Finset Mark) := he ▸ Finset.mem_singleton_self 0
  norm_num at hm

end Topo.MarkedSphere.HatcherSurgery.Concrete
