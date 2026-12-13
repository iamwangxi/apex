import Topo.OctagonAnalyticVertexChart

/-! Coordinates on a band using identity on one side and holomorphic inversion on the other. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo.HolomorphicCoordinates

def foldedRadius (h : BandHeight) : ℝ :=
  if 0 ≤ h.1 then 1 - h.1 else (1 + h.1)⁻¹

theorem foldedRadius_pos (h : BandHeight) : 0 < foldedRadius h := by
  unfold foldedRadius
  split_ifs with hh
  · linarith [h.2.2]
  · exact inv_pos.mpr (by linarith [h.2.1])

theorem foldedRadius_of_nonneg (h : BandHeight) (hh : 0 ≤ h.1) :
    foldedRadius h = (heightRadius h : ℝ) := by
  simp [foldedRadius, heightRadius, hh, abs_of_nonneg hh]

theorem foldedRadius_of_neg (h : BandHeight) (hh : h.1 < 0) :
    foldedRadius h = (heightRadius h : ℝ)⁻¹ := by
  simp [foldedRadius, heightRadius, not_le.mpr hh, abs_of_neg hh]

theorem foldedRadius_continuous : Continuous foldedRadius := by
  apply Continuous.if_le
    (continuous_const.sub continuous_subtype_val)
    ((continuous_const.add continuous_subtype_val).inv₀
      (fun h ↦ ne_of_gt (by change 0 < 1 + h.1; linarith [h.2.1])))
    continuous_const continuous_subtype_val
  intro h hh
  simp [← hh]

theorem foldedRadius_injective : Function.Injective foldedRadius := by
  intro h g he
  by_cases hh : 0 ≤ h.1 <;> by_cases hg : 0 ≤ g.1
  · simp only [foldedRadius, hh, hg, ite_true] at he
    exact Subtype.ext (by linarith)
  · have hg' : g.1 < 0 := lt_of_not_ge hg
    have hex : 1 < foldedRadius g := by
      rw [foldedRadius, ite_eq_right hg]
      exact (one_lt_inv₀ (by linarith [g.2.1] : 0 < 1 + g.1)).mpr (by linarith)
    have hle : foldedRadius h ≤ 1 := by simp [foldedRadius, hh]
    linarith
  · have hh' : h.1 < 0 := lt_of_not_ge hh
    have hex : 1 < foldedRadius h := by
      rw [foldedRadius, ite_eq_right hh]
      exact (one_lt_inv₀ (by linarith [h.2.1] : 0 < 1 + h.1)).mpr (by linarith)
    have hle : foldedRadius g ≤ 1 := by simp [foldedRadius, hg]
    linarith
  · simp only [foldedRadius, hh, hg, ite_false, inv_inj] at he
    exact Subtype.ext (by linarith)

def bandComplexCoordinate {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) : ℂ :=
  (foldedRadius p.2 : ℂ) * (edge k (bandTime ha hb p.1)).1

theorem bandComplexCoordinate_norm {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) : ‖bandComplexCoordinate k ha hb p‖ = foldedRadius p.2 := by
  rw [bandComplexCoordinate, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (foldedRadius_pos p.2), edge_on_boundary k (bandTime ha hb p.1), mul_one]

theorem bandComplexCoordinate_continuous {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Continuous (bandComplexCoordinate k ha hb) := by
  have ht : Continuous (fun p : EdgeBand a b ↦ bandTime ha hb p.1) :=
    (continuous_subtype_val.comp continuous_fst).subtype_mk _
  exact (Complex.continuous_ofReal.comp (foldedRadius_continuous.comp continuous_snd)).mul
    (continuous_subtype_val.comp ((edge_continuous k).comp ht))

theorem bandComplexCoordinate_injective {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1) :
    Function.Injective (bandComplexCoordinate k ha hb) := by
  intro p q h
  have hn := congrArg norm h
  rw [bandComplexCoordinate_norm, bandComplexCoordinate_norm] at hn
  have hheight := foldedRadius_injective hn
  have ht : edge k (bandTime ha hb p.1) = edge k (bandTime ha hb q.1) := by
    apply Subtype.ext
    unfold bandComplexCoordinate at h
    rw [hheight] at h
    exact mul_left_cancel₀ (by exact_mod_cast (ne_of_gt (foldedRadius_pos q.2))) h
  have htime := (edge_interior_unique (bandTime_strict ha hb p.1) ht).2
  exact Prod.ext (Subtype.ext (congrArg (fun t : unitInterval ↦ t.1) htime)) hheight

theorem bandComplexCoordinate_isClosedEmbedding {a b : ℝ} (k : Fin 8)
    (ha : 0 < a) (hb : b < 1) : IsClosedEmbedding (bandComplexCoordinate k ha hb) :=
  (bandComplexCoordinate_continuous k ha hb).isClosedEmbedding
    (bandComplexCoordinate_injective k ha hb)

theorem seamExchange_mate_edge (k : Fin 8) (t : unitInterval) :
    seamExchange k (edge (mate k) (unitInterval.symm t)).1 = (edge k t).1 := by
  rw [← seamExchange_edge]
  exact seamExchange_involutive k _

theorem seamExchange_real_mul (k : Fin 8) (r : ℝ) (z : ℂ) :
    seamExchange k ((r : ℂ) * z) = (r⁻¹ : ℝ) * seamExchange k z := by
  simp [seamExchange, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

/-- The primary side uses the identity disk coordinate. -/
theorem bandComplexCoordinate_primary {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) (hp : 0 ≤ p.2.1) :
    bandComplexCoordinate k ha hb p =
      (sectorPoint k (heightRadius p.2) (bandTime ha hb p.1)).1 := by
  rw [bandComplexCoordinate, foldedRadius_of_nonneg p.2 hp]
  rfl

/-- The mate side uses the holomorphic inversion. -/
theorem bandComplexCoordinate_mate {a b : ℝ} (k : Fin 8) (ha : 0 < a) (hb : b < 1)
    (p : EdgeBand a b) (hp : p.2.1 < 0) :
    bandComplexCoordinate k ha hb p = seamExchange k
      (sectorPoint (mate k) (heightRadius p.2) (unitInterval.symm (bandTime ha hb p.1))).1 := by
  rw [bandComplexCoordinate, foldedRadius_of_neg p.2 hp]
  change _ = seamExchange k ((heightRadius p.2 : ℂ) *
    (edge (mate k) (unitInterval.symm (bandTime ha hb p.1))).1)
  rw [seamExchange_real_mul, seamExchange_mate_edge]

end Topo.GenusTwo.HolomorphicCoordinates
