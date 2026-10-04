import Topo.BranchRadialNormalizationOctahedralSegments
import Topo.BranchRadialNormalizationFiniteFan

/-! Explicit coordinates at the +e₀ octahedral vertex.  These are gnomonic
coordinates on the round sphere; they take every incident octahedral edge
segment to a radial line. They need not be the target of a given square chart. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute
open MarkedSphere ClassicalInputs

def poleVector (z : ℂ) : Three :=
  PiLp.single 2 0 1 + PiLp.single 2 1 z.re + PiLp.single 2 2 z.im

@[simp] theorem poleVector_zero (z : ℂ) : poleVector z 0 = 1 := by simp [poleVector]
@[simp] theorem poleVector_one (z : ℂ) : poleVector z 1 = z.re := by simp [poleVector]
@[simp] theorem poleVector_two (z : ℂ) : poleVector z 2 = z.im := by simp [poleVector]
theorem poleVector_nonzero (z : ℂ) : poleVector z ≠ 0 := by
  intro he
  have h := congrArg (fun v : Three ↦ v 0) he
  simpa using h
theorem continuous_poleVector : Continuous poleVector := by
  have hc : Continuous (fun z : ℂ ↦ (poleVector z).ofLp) := by
    apply continuous_pi
    intro i
    change Continuous (fun z : ℂ ↦ poleVector z i)
    fin_cases i
    · exact (continuous_const : Continuous (fun _ : ℂ ↦ (1 : ℝ))).congr
        (fun z ↦ (poleVector_zero z).symm)
    · exact Complex.continuous_re.congr (fun z ↦ (poleVector_one z).symm)
    · exact Complex.continuous_im.congr (fun z ↦ (poleVector_two z).symm)
  exact (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp hc

def conePoint (z : ℂ) : Space :=
  ⟨‖poleVector z‖⁻¹ • poleVector z, by
    have hn := norm_ne_zero_iff.mpr (poleVector_nonzero z)
    simp [norm_smul, inv_mul_cancel₀ hn]⟩

theorem conePoint_continuous : Continuous conePoint :=
  (((continuous_poleVector.norm.inv₀ (fun z ↦ norm_ne_zero_iff.mpr (poleVector_nonzero z))).smul
    continuous_poleVector)).subtype_mk _

@[simp] theorem conePoint_coord0 (z : ℂ) : (conePoint z).1 0 = ‖poleVector z‖⁻¹ := by
  simp [conePoint, PiLp.smul_apply]
@[simp] theorem conePoint_coord1 (z : ℂ) :
    (conePoint z).1 1 = ‖poleVector z‖⁻¹ * z.re := by simp [conePoint, PiLp.smul_apply]
@[simp] theorem conePoint_coord2 (z : ℂ) :
    (conePoint z).1 2 = ‖poleVector z‖⁻¹ * z.im := by simp [conePoint, PiLp.smul_apply]

def hemisphere : Set Space := {x | 0 < x.1 0}
def coneCoord (x : Space) : ℂ := ⟨x.1 1 / x.1 0, x.1 2 / x.1 0⟩

theorem coneCoord_point (z : ℂ) : coneCoord (conePoint z) = z := by
  have hn := inv_ne_zero (norm_ne_zero_iff.mpr (poleVector_nonzero z))
  apply Complex.ext <;> simp [coneCoord] <;>
    field_simp [norm_ne_zero_iff.mpr (poleVector_nonzero z)]

theorem poleVector_coord (x : hemisphere) :
    poleVector (coneCoord x.1) = (x.1.1 0)⁻¹ • x.1.1 := by
  have hx0 : x.1.1 0 ≠ 0 := ne_of_gt x.2
  ext i
  fin_cases i
  · simp [PiLp.smul_apply, hx0]
  · simp [PiLp.smul_apply, coneCoord, div_eq_mul_inv, mul_comm] <;> ring
  · simp [PiLp.smul_apply, coneCoord, div_eq_mul_inv, mul_comm] <;> ring

theorem conePoint_coord (x : hemisphere) : conePoint (coneCoord x.1) = x.1 := by
  have hx0 : x.1.1 0 ≠ 0 := ne_of_gt x.2
  have hxnorm : ‖x.1.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using x.1.2
  have hn : ‖poleVector (coneCoord x.1)‖ = (x.1.1 0)⁻¹ := by
    rw [poleVector_coord, norm_smul, hxnorm, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr x.2)]
  apply Subtype.ext
  change ‖poleVector (coneCoord x.1)‖⁻¹ • poleVector (coneCoord x.1) = x.1.1
  rw [hn, inv_inv, poleVector_coord, smul_smul, mul_inv_cancel₀ hx0, one_smul]

def coneHomeomorph : ℂ ≃ₜ hemisphere where
  toFun z := ⟨conePoint z, by
    change 0 < (conePoint z).1 0
    rw [conePoint_coord0]
    exact inv_pos.mpr (norm_pos_iff.mpr (poleVector_nonzero z))⟩
  invFun x := coneCoord x.1
  left_inv := coneCoord_point
  right_inv x := Subtype.ext (conePoint_coord x)
  continuous_toFun := conePoint_continuous.subtype_mk (fun z ↦ by
    change 0 < (conePoint z).1 0
    rw [conePoint_coord0]
    exact inv_pos.mpr (norm_pos_iff.mpr (poleVector_nonzero z)))
  continuous_invFun := by
    have he (i : Fin 3) : Continuous (fun x : hemisphere ↦ x.1.1 i) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hn : ∀ x : hemisphere, x.1.1 0 ≠ 0 := fun x ↦ ne_of_gt x.2
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((he 1 |>.div (he 0) hn).prodMk (he 2 |>.div (he 0) hn))

theorem hemisphere_open : IsOpen hemisphere :=
  isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtype_val)

theorem conePoint_openEmbedding : IsOpenEmbedding conePoint := by
  convert hemisphere_open.isOpenEmbedding_subtypeVal.comp coneHomeomorph.isOpenEmbedding using 1
  rfl

theorem conePoint_center : conePoint 0 = mark 0 := by
  apply Subtype.ext
  have hz : poleVector 0 = vertex0 := by
    ext i
    fin_cases i <;> simp [poleVector, vertex0, markVector, PiLp.single_apply]
  change ‖poleVector 0‖⁻¹ • poleVector 0 = markVector 0
  rw [hz]
  simp [vertex0, markVector]

theorem conePoint_marks (z : ℂ) (hz : conePoint z ∈ marks) : z = 0 := by
  obtain ⟨i, hi⟩ := hz
  have hpos : 0 < (mark i).1 0 := by
    rw [hi]
    rw [conePoint_coord0]
    exact inv_pos.mpr (norm_pos_iff.mpr (poleVector_nonzero z))
  have him : i = 0 := by
    fin_cases i <;> norm_num [mark, markVector, PiLp.single_apply] at hpos
    rfl
  subst i
  apply conePoint_openEmbedding.injective
  exact hi.symm.trans conePoint_center.symm

/-- The gnomonic chart reads the TWO transverse coordinates of an incident
octahedral line as a positive scalar times the same fixed vector. -/
theorem incident_coordinates {q : Three} (h : OctahedralFacePair vertex0 q)
    (t : unitInterval) (ht : t ≠ 1) :
    coneCoord (faceParam h t) =
      (⟨((t : ℝ) / (1 - (t : ℝ) + (t : ℝ) * q 0)) * q 1,
        ((t : ℝ) / (1 - (t : ℝ) + (t : ℝ) * q 0)) * q 2⟩ : ℂ) := by
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by intro he; exact ht (Subtype.ext he))
  have hq0 : 0 ≤ q 0 := by
    obtain ⟨_, _, sign, hs, hp, hq⟩ := h
    have hv : vertex0 0 = 1 := by simp [vertex0, markVector]
    rcases hs 0 with he | he
    · have hh := hq 0; simpa only [he, one_mul] using hh
    · have hh := hp 0; rw [he, hv] at hh; norm_num at hh
  have hden : 0 < 1 - (t : ℝ) + (t : ℝ) * q 0 :=
    add_pos_of_pos_of_nonneg (sub_pos.mpr ht1) (mul_nonneg t.2.1 hq0)
  have hn : ‖mix vertex0 q t‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (face_mix_nonzero h t))
  have hcoord : coneCoord (faceParam h t) =
      (⟨mix vertex0 q t 1 / mix vertex0 q t 0,
        mix vertex0 q t 2 / mix vertex0 q t 0⟩ : ℂ) := by
    apply Complex.ext
    · change (‖mix vertex0 q t‖⁻¹ * mix vertex0 q t 1) /
        (‖mix vertex0 q t‖⁻¹ * mix vertex0 q t 0) = _
      exact mul_div_mul_left _ _ hn
    · change (‖mix vertex0 q t‖⁻¹ * mix vertex0 q t 2) /
        (‖mix vertex0 q t‖⁻¹ * mix vertex0 q t 0) = _
      exact mul_div_mul_left _ _ hn
  rw [hcoord]
  apply Complex.ext <;> simp [mix, vertex0, markVector, PiLp.smul_apply] <;> ring

end Topo.BranchRadialNormalizationPLRoute
