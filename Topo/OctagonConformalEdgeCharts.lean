import Topo.OctagonConformalEdgeCoordinates

/-! Open edge charts realizing the identity/inversion seam coordinates. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.HolomorphicCoordinates

def bandLogRectangle (k : Fin 8) (a b : ℝ) : Set ℂ :=
  {w | w.re ∈ Ioo (-Real.log 2) (Real.log 2) ∧
    w.im ∈ Ioo (2 * Real.pi * ((k : ℝ) + a) / 8) (2 * Real.pi * ((k : ℝ) + b) / 8)}

def bandComplexPatch (k : Fin 8) (a b : ℝ) : Set ℂ :=
  Complex.exp '' bandLogRectangle k a b

theorem bandComplexPatch_isOpen (k : Fin 8) (a b : ℝ) : IsOpen (bandComplexPatch k a b) := by
  apply Complex.isOpenMap_exp
  exact (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

theorem bandComplexPatch_subset_range {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    bandComplexPatch k a b ⊆ Set.range
      (fun p : edgeBandInterior a b ↦ bandComplexCoordinate k ha hb p.1) := by
  rintro z ⟨w, hw, rfl⟩
  let r : ℝ := Real.exp w.re
  have hr : 1 / 2 < r ∧ r < 2 := by
    constructor
    · have h := Real.exp_lt_exp.mpr hw.1.1
      simpa [r, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
    · have h := Real.exp_lt_exp.mpr hw.1.2
      simpa [r, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using h
  let t : ℝ := 8 * w.im / (2 * Real.pi) - (k : ℝ)
  have hscale : 2 * Real.pi * ((k : ℝ) + t) = 8 * w.im := by
    dsimp [t]
    field_simp
    ring
  have ht : a < t ∧ t < b := by
    constructor <;> nlinarith [hw.2.1, hw.2.2, Real.pi_pos]
  have hangle : 2 * Real.pi * ((k : ℝ) + t) / 8 = w.im := by linarith
  have hheight : ∃ h : BandHeight, |h.1| < 1 / 2 ∧ foldedRadius h = r := by
    by_cases hw0 : w.re ≤ 0
    · have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr hw0
      let h : BandHeight := ⟨1 - r, by constructor <;> linarith⟩
      refine ⟨h, ?_, ?_⟩
      · change |1 - r| < 1 / 2
        rw [abs_of_nonneg (by linarith)]
        linarith
      · change (if 0 ≤ 1 - r then 1 - (1 - r) else (1 + (1 - r))⁻¹) = r
        rw [ite_eq_left (by linarith)]
        ring
    · have hr1 : 1 < r := Real.one_lt_exp_iff.mpr (lt_of_not_ge hw0)
      have hri : 1 / 2 < r⁻¹ := by
        have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2)
          (by linarith : 0 < r)).mpr hr.2
        norm_num at h
        exact h
      have hri1 : r⁻¹ < 1 := (inv_lt_one₀ (by linarith : 0 < r)).mpr hr1
      let h : BandHeight := ⟨r⁻¹ - 1, by constructor <;> linarith⟩
      refine ⟨h, ?_, ?_⟩
      · change |r⁻¹ - 1| < 1 / 2
        rw [abs_of_neg (by linarith)]
        linarith
      · change (if 0 ≤ r⁻¹ - 1 then 1 - (r⁻¹ - 1) else (1 + (r⁻¹ - 1))⁻¹) = r
        rw [ite_eq_right (by linarith), show 1 + (r⁻¹ - 1) = r⁻¹ by ring, inv_inv]
  obtain ⟨h, hh, hrad⟩ := hheight
  let T : Icc a b := ⟨t, ht.1.le, ht.2.le⟩
  let p : edgeBandInterior a b := ⟨(T, h), ht.1, ht.2, hh⟩
  refine ⟨p, ?_⟩
  change (foldedRadius h : ℂ) * (edge k (bandTime ha hb T)).1 = Complex.exp w
  rw [hrad, edge_coe]
  have htime : (bandTime ha hb T : ℝ) = t := rfl
  rw [htime, hangle]
  change (Real.exp w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) = Complex.exp w
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

def conformalBandDomain {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Set (edgeBandInterior a b) :=
  {p | bandComplexCoordinate k ha hb p.1 ∈ bandComplexPatch k a b}

theorem conformalBandDomain_isOpen {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    IsOpen (conformalBandDomain k ha hb) :=
  (bandComplexPatch_isOpen k a b).preimage
    ((bandComplexCoordinate_continuous k ha hb).comp continuous_subtype_val)

def seamBandPoint {a b : ℝ} (t : unitInterval) (hat : a < t) (htb : (t : ℝ) < b) :
    edgeBandInterior a b :=
  ⟨(⟨t, hat.le, htb.le⟩, ⟨0, by norm_num⟩), hat, htb, by norm_num⟩

theorem seamBandPoint_mem {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (t : unitInterval) (hat : a < t) (htb : (t : ℝ) < b) :
    seamBandPoint t hat htb ∈ conformalBandDomain k ha hb := by
  let w : ℂ := (2 * Real.pi * ((k : ℝ) + t) / 8 : ℝ) * Complex.I
  refine ⟨w, ?_, ?_⟩
  · have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    constructor
    · simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero]
      constructor <;> linarith
    · simp only [w, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
      constructor <;> nlinarith [Real.pi_pos]
  · change Complex.exp w = bandComplexCoordinate k ha hb (seamBandPoint t hat htb).1
    rw [bandComplexCoordinate_primary k ha hb _ (by norm_num [seamBandPoint])]
    have hrad : heightRadius (seamBandPoint t hat htb).1.2 = 1 := by
      apply Subtype.ext
      simp [heightRadius, seamBandPoint]
    rw [hrad]
    rw [sectorPoint_one]
    simpa [w, seamBandPoint, bandTime] using (edge_coe k t).symm

theorem conformalBandDomain_nonempty {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) : Nonempty (conformalBandDomain k ha hb) := by
  let t : unitInterval := ⟨(a + b) / 2, by constructor <;> linarith⟩
  exact ⟨⟨seamBandPoint t (by dsimp [t]; linarith) (by dsimp [t]; linarith),
    seamBandPoint_mem k ha hb t _ _⟩⟩

def conformalSourceMap {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    conformalBandDomain k ha hb → Space := edgeBandInteriorMap k ha hb ∘ Subtype.val

def conformalTargetMap {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    conformalBandDomain k ha hb → ℂ :=
  (fun p : edgeBandInterior a b ↦ bandComplexCoordinate k ha hb p.1) ∘ Subtype.val

theorem conformalSourceMap_isOpenEmbedding {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    IsOpenEmbedding (conformalSourceMap k ha hb) :=
  (edgeBandInteriorMap_isOpenEmbedding k ha hb).comp
    (conformalBandDomain_isOpen k ha hb).isOpenEmbedding_subtypeVal

theorem conformalTargetMap_isOpenEmbedding {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    IsOpenEmbedding (conformalTargetMap k ha hb) := by
  let f := fun p : edgeBandInterior a b ↦ bandComplexCoordinate k ha hb p.1
  have hf : IsEmbedding f := (bandComplexCoordinate_isClosedEmbedding k ha hb).isEmbedding.comp
    IsEmbedding.subtypeVal
  refine ⟨hf.comp IsEmbedding.subtypeVal, ?_⟩
  rw [conformalTargetMap, Set.range_comp, Subtype.range_coe_subtype]
  apply embedding_image_open_in_open_range hf (conformalBandDomain_isOpen k ha hb)
    (bandComplexPatch_isOpen k a b) (bandComplexPatch_subset_range k ha hb)
  rintro x ⟨p, hp, rfl⟩
  exact hp

def conformalEdgeChart {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    OpenPartialHomeomorph Space ℂ := by
  letI := conformalBandDomain_nonempty k ha hb hab
  exact (conformalSourceMap_isOpenEmbedding k ha hb |>.toOpenPartialHomeomorph
    (conformalSourceMap k ha hb)).symm.trans
      (conformalTargetMap_isOpenEmbedding k ha hb |>.toOpenPartialHomeomorph
        (conformalTargetMap k ha hb))

theorem conformalEdgeChart_source {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    (conformalEdgeChart k ha hb hab).source = Set.range (conformalSourceMap k ha hb) := by
  simp [conformalEdgeChart]

theorem conformalEdgeChart_contains {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (t : unitInterval) (hat : a < t) (htb : (t : ℝ) < b) :
    projection (edge k t) ∈ (conformalEdgeChart k ha hb hab).source := by
  rw [conformalEdgeChart_source]
  refine ⟨⟨seamBandPoint t hat htb, seamBandPoint_mem k ha hb t hat htb⟩, ?_⟩
  simp [conformalSourceMap, edgeBandInteriorMap, edgeBandMap, seamBandPoint,
    heightRadius, sectorPoint, bandTime, projection]

theorem conformalEdgeChart_apply {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (p : conformalBandDomain k ha hb) :
    conformalEdgeChart k ha hb hab (conformalSourceMap k ha hb p) =
      conformalTargetMap k ha hb p := by
  simp [conformalEdgeChart, OpenPartialHomeomorph.trans_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

theorem conformalEdgeChart_primary {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (p : conformalBandDomain k ha hb) (hp : 0 ≤ p.1.1.2.1) :
    conformalEdgeChart k ha hb hab (conformalSourceMap k ha hb p) =
      (sectorPoint k (heightRadius p.1.1.2) (bandTime ha hb p.1.1.1)).1 := by
  rw [conformalEdgeChart_apply]
  exact bandComplexCoordinate_primary k ha hb p.1.1 hp

theorem conformalEdgeChart_mate {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (p : conformalBandDomain k ha hb) (hp : p.1.1.2.1 < 0) :
    conformalEdgeChart k ha hb hab (conformalSourceMap k ha hb p) = seamExchange k
      (sectorPoint (mate k) (heightRadius p.1.1.2)
        (unitInterval.symm (bandTime ha hb p.1.1.1))).1 := by
  rw [conformalEdgeChart_apply]
  exact bandComplexCoordinate_mate k ha hb p.1.1 hp

end Topo.GenusTwo.HolomorphicCoordinates
