import Topo.CappedTorusBridgeMotions
import Topo.CappedTorusBridgeRadial

/-! A literal radial expansion motion of the capped polygon.  For `0 < ε ≤ 1/2` the
radial map with profile `P ε` (piecewise linear, `P ε ε = 1/2`) is the identity on the
outer circle, so it descends to the quotient; it is isotoped to the identity by moving
`ε` linearly to `1/2`. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge.Expand
open CappedTorusModel.CappedPolygon

/-- scaling factor `P ε r / r` of the radial map. -/
def lam (ε r : ℝ) : ℝ := 1 / (2 * (1 - ε)) + (1 - 2 * ε) / (2 * (1 - ε) * max r ε)
/-- scaling factor of the inverse radial map. -/
def mu (ε s : ℝ) : ℝ := 2 * (1 - ε) - (1 - 2 * ε) / max s (1 / 2)

section Real
variable {ε r s : ℝ}

theorem lam_of_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : r ≤ ε) :
    lam ε r = 1 / (2 * ε) := by
  have ha : 1 - ε ≠ 0 := by intro h; linarith
  have hε : ε ≠ 0 := h0.ne'
  unfold lam
  rw [max_eq_right hr]
  field_simp
  ring

theorem lam_mul_of_ge (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : ε ≤ r) :
    lam ε r * r = (r + 1 - 2 * ε) / (2 * (1 - ε)) := by
  have ha : 1 - ε ≠ 0 := by intro h; linarith
  have hr0 : r ≠ 0 := (lt_of_lt_of_le h0 hr).ne'
  unfold lam
  rw [max_eq_left hr]
  field_simp
  ring

theorem lam_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : 0 ≤ r) : 0 < lam ε r := by
  unfold lam
  have ha : 0 < 1 - ε := by linarith
  have hb : 0 ≤ 1 - 2 * ε := by linarith
  have hm : 0 < max r ε := lt_of_lt_of_le h0 (le_max_right _ _)
  have : 0 ≤ (1 - 2 * ε) / (2 * (1 - ε) * max r ε) := by positivity
  have h2 : 0 < 1 / (2 * (1 - ε)) := by positivity
  linarith

theorem lam_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : lam ε 1 = 1 := by
  have ha : 1 - ε ≠ 0 := by intro h; linarith
  have hm : max (1 : ℝ) ε = 1 := max_eq_left (by linarith)
  unfold lam
  rw [hm]
  field_simp
  ring

theorem lam_half (r : ℝ) : lam (1 / 2) r = 1 := by
  unfold lam
  norm_num

theorem P_le_half_iff (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : 0 ≤ r) :
    lam ε r * r ≤ 1 / 2 ↔ r ≤ ε := by
  have ha : 0 < 1 - ε := by linarith
  by_cases hle : r ≤ ε
  · have hP : lam ε r * r = r / (2 * ε) := by
      rw [lam_of_le h0 h1 hle]; field_simp
    have : lam ε r * r ≤ 1 / 2 := by
      rw [hP, div_le_iff₀ (by positivity)]; linarith
    exact ⟨fun _ ↦ hle, fun _ ↦ this⟩
  · push_neg at hle
    have hP := lam_mul_of_ge h0 h1 hle.le
    have : ¬ lam ε r * r ≤ 1 / 2 := by
      rw [hP, not_le, lt_div_iff₀ (by positivity)]; linarith
    exact ⟨fun h ↦ (this h).elim, fun h ↦ (not_le.mpr hle h).elim⟩

theorem P_le_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    lam ε r * r ≤ 1 := by
  have ha : 0 < 1 - ε := by linarith
  by_cases hle : r ≤ ε
  · have := (P_le_half_iff h0 h1 hr).mpr hle
    linarith
  · push_neg at hle
    rw [lam_mul_of_ge h0 h1 hle.le, div_le_one (by positivity)]
    linarith

theorem mu_of_le (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : s ≤ 1 / 2) : mu ε s = 2 * ε := by
  unfold mu
  rw [max_eq_right hs]
  field_simp
  ring

theorem mu_mul_of_ge (hs : 1 / 2 ≤ s) :
    mu ε s * s = 2 * (1 - ε) * s - (1 - 2 * ε) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  unfold mu
  rw [max_eq_left hs]
  field_simp

theorem mu_pos (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : 0 ≤ s) : 0 < mu ε s := by
  unfold mu
  have hb : 0 ≤ 1 - 2 * ε := by linarith
  have hm : (1 / 2 : ℝ) ≤ max s (1 / 2) := le_max_right _ _
  have hm0 : 0 < max s (1 / 2) := lt_of_lt_of_le (by norm_num) hm
  have : (1 - 2 * ε) / max s (1 / 2) ≤ 2 * (1 - 2 * ε) := by
    rw [div_le_iff₀ hm0]; nlinarith
  linarith

theorem mu_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : mu ε 1 = 1 := by
  have hm : max (1 : ℝ) (1 / 2) = 1 := max_eq_left (by norm_num)
  unfold mu
  rw [hm]
  ring

theorem Q_le_one (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    mu ε s * s ≤ 1 := by
  by_cases hle : s ≤ 1 / 2
  · rw [mu_of_le h0 h1 hle]; nlinarith
  · push_neg at hle
    rw [mu_mul_of_ge hle.le]; nlinarith

theorem Q_P (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hr : 0 ≤ r) :
    (lam ε r * r) * mu ε (lam ε r * r) = r := by
  have ha : 0 < 1 - ε := by linarith
  by_cases hle : r ≤ ε
  · have hP : lam ε r * r = r / (2 * ε) := by
      rw [lam_of_le h0 h1 hle]; field_simp
    have hPle : lam ε r * r ≤ 1 / 2 := (P_le_half_iff h0 h1 hr).mpr hle
    rw [mu_of_le h0 h1 hPle, hP]
    field_simp
  · push_neg at hle
    have hP := lam_mul_of_ge h0 h1 hle.le
    have hPge : 1 / 2 ≤ lam ε r * r := by
      rw [hP, le_div_iff₀ (by positivity)]; linarith
    rw [mul_comm, mu_mul_of_ge hPge, hP]
    field_simp
    ring

theorem P_Q (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hs : 0 ≤ s) :
    lam ε (mu ε s * s) * (mu ε s * s) = s := by
  have ha : 0 < 1 - ε := by linarith
  by_cases hle : s ≤ 1 / 2
  · have hq : mu ε s * s = 2 * ε * s := by rw [mu_of_le h0 h1 hle]
    have hqle : mu ε s * s ≤ ε := by rw [hq]; nlinarith
    rw [lam_of_le h0 h1 hqle, hq]
    field_simp
  · push_neg at hle
    have hq := mu_mul_of_ge (ε := ε) hle.le
    have hqge : ε ≤ mu ε s * s := by rw [hq]; nlinarith
    rw [lam_mul_of_ge h0 h1 hqge, hq]
    field_simp
    ring

end Real


section DiskMaps

theorem norm_le_one (x : Disk) : ‖x.1‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using x.2

/-- the radial expansion on the closed disk -/
def fwd (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) : Disk :=
  ⟨lam ε ‖x.1‖ • x.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (lam_pos hε.1 hε.2 (norm_nonneg _))]
    exact P_le_one hε.1 hε.2 (norm_nonneg _) (norm_le_one x)⟩

/-- the inverse radial contraction on the closed disk -/
def bwd (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) : Disk :=
  ⟨mu ε ‖x.1‖ • x.1, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mu_pos hε.1 hε.2 (norm_nonneg _))]
    exact Q_le_one hε.1 hε.2 (norm_nonneg _) (norm_le_one x)⟩

theorem fwd_norm (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    ‖(fwd ε hε x).1‖ = lam ε ‖x.1‖ * ‖x.1‖ := by
  change ‖lam ε ‖x.1‖ • x.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lam_pos hε.1 hε.2 (norm_nonneg _))]

theorem bwd_norm (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    ‖(bwd ε hε x).1‖ = mu ε ‖x.1‖ * ‖x.1‖ := by
  change ‖mu ε ‖x.1‖ • x.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mu_pos hε.1 hε.2 (norm_nonneg _))]

theorem fwd_of_norm_one (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) {x : Disk} (hx : ‖x.1‖ = 1) :
    fwd ε hε x = x := by
  apply Subtype.ext
  change lam ε ‖x.1‖ • x.1 = x.1
  rw [hx, lam_one hε.1 hε.2, one_smul]

theorem bwd_of_norm_one (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) {x : Disk} (hx : ‖x.1‖ = 1) :
    bwd ε hε x = x := by
  apply Subtype.ext
  change mu ε ‖x.1‖ • x.1 = x.1
  rw [hx, mu_one hε.1 hε.2, one_smul]

theorem bwd_fwd (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    bwd ε hε (fwd ε hε x) = x := by
  apply Subtype.ext
  change mu ε ‖(fwd ε hε x).1‖ • (lam ε ‖x.1‖ • x.1) = x.1
  rw [fwd_norm, smul_smul]
  by_cases hx : x.1 = 0
  · simp [hx]
  · have hr : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    have h := Q_P hε.1 hε.2 (norm_nonneg x.1)
    have h1 : mu ε (lam ε ‖x.1‖ * ‖x.1‖) * lam ε ‖x.1‖ = 1 := by
      apply mul_right_cancel₀ hr.ne'
      linarith [h, mul_comm (lam ε ‖x.1‖ * ‖x.1‖) (mu ε (lam ε ‖x.1‖ * ‖x.1‖)),
        mul_assoc (mu ε (lam ε ‖x.1‖ * ‖x.1‖)) (lam ε ‖x.1‖) ‖x.1‖]
    rw [h1, one_smul]

theorem fwd_bwd (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    fwd ε hε (bwd ε hε x) = x := by
  apply Subtype.ext
  change lam ε ‖(bwd ε hε x).1‖ • (mu ε ‖x.1‖ • x.1) = x.1
  rw [bwd_norm, smul_smul]
  by_cases hx : x.1 = 0
  · simp [hx]
  · have hr : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    have h := P_Q hε.1 hε.2 (norm_nonneg x.1)
    have h1 : lam ε (mu ε ‖x.1‖ * ‖x.1‖) * mu ε ‖x.1‖ = 1 := by
      apply mul_right_cancel₀ hr.ne'
      linarith [h, mul_assoc (lam ε (mu ε ‖x.1‖ * ‖x.1‖)) (mu ε ‖x.1‖) ‖x.1‖]
    rw [h1, one_smul]

end DiskMaps

section Quotient

/-- radial expansion on the capped polygon -/
def expandMap (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) : Space → Space :=
  Quotient.lift (fun x ↦ projection (fwd ε hε x)) (by
    intro x y h
    rcases related_eq_or_outer h with rfl | ⟨hx, hy⟩
    · rfl
    · rw [fwd_of_norm_one ε hε hx, fwd_of_norm_one ε hε hy]
      exact Quotient.sound h)

/-- radial contraction on the capped polygon -/
def contractMap (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) : Space → Space :=
  Quotient.lift (fun x ↦ projection (bwd ε hε x)) (by
    intro x y h
    rcases related_eq_or_outer h with rfl | ⟨hx, hy⟩
    · rfl
    · rw [bwd_of_norm_one ε hε hx, bwd_of_norm_one ε hε hy]
      exact Quotient.sound h)

@[simp] theorem expandMap_projection (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    expandMap ε hε (projection x) = projection (fwd ε hε x) := rfl

@[simp] theorem contractMap_projection (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (x : Disk) :
    contractMap ε hε (projection x) = projection (bwd ε hε x) := rfl

def expandEquiv (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) : Space ≃ Space where
  toFun := expandMap ε hε
  invFun := contractMap ε hε
  left_inv y := by
    induction y using Quotient.inductionOn with | _ x =>
    change projection (bwd ε hε (fwd ε hε x)) = projection x
    rw [bwd_fwd]
  right_inv y := by
    induction y using Quotient.inductionOn with | _ x =>
    change projection (fwd ε hε (bwd ε hε x)) = projection x
    rw [fwd_bwd]

theorem radius_expandMap (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (y : Space) :
    radius (expandMap ε hε y) = lam ε (radius y) * radius y := by
  induction y using Quotient.inductionOn with | _ x =>
  change radius (projection (fwd ε hε x)) = lam ε (radius (projection x)) * radius (projection x)
  rw [radius_projection, radius_projection, fwd_norm]

theorem radius_expandMap_le (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (y : Space) :
    radius (expandMap ε hε y) ≤ 1 / 2 ↔ radius y ≤ ε := by
  rw [radius_expandMap]
  induction y using Quotient.inductionOn with | _ x =>
  exact P_le_half_iff hε.1 hε.2 (norm_nonneg x.1)

end Quotient


section Family

/-- the parameter path from `1/2` (time `0`) to `e₁` (time `1`) -/
def epsPath (e₁ : ℝ) (t : unitInterval) : ℝ := (1 - (t : ℝ)) / 2 + (t : ℝ) * e₁

theorem epsPath_mem {e₁ : ℝ} (h0 : 0 < e₁) (h1 : e₁ ≤ 1 / 2) (t : unitInterval) :
    0 < epsPath e₁ t ∧ epsPath e₁ t ≤ 1 / 2 := by
  have ht0 := t.2.1
  have ht1 := t.2.2
  unfold epsPath
  constructor <;> nlinarith

theorem epsPath_zero (e₁ : ℝ) : epsPath e₁ 0 = 1 / 2 := by simp [epsPath]

theorem epsPath_one (e₁ : ℝ) : epsPath e₁ 1 = e₁ := by simp [epsPath]

theorem continuous_epsPath (e₁ : ℝ) : Continuous (epsPath e₁) := by
  unfold epsPath; fun_prop

theorem continuous_fwdFamily {e₁ : ℝ} (h0 : 0 < e₁) (h1 : e₁ ≤ 1 / 2) :
    Continuous (fun p : Disk × unitInterval ↦
      fwd (epsPath e₁ p.2) (epsPath_mem h0 h1 p.2) p.1) := by
  apply Continuous.subtype_mk
  change Continuous (fun p : Disk × unitInterval ↦ lam (epsPath e₁ p.2) ‖p.1.1‖ • p.1.1)
  have hv : Continuous (fun p : Disk × unitInterval ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hlam : Continuous (fun p : Disk × unitInterval ↦ lam (epsPath e₁ p.2) ‖p.1.1‖) := by
    unfold lam
    have he : Continuous (fun p : Disk × unitInterval ↦ epsPath e₁ p.2) :=
      (continuous_epsPath e₁).comp continuous_snd
    have hn : Continuous (fun p : Disk × unitInterval ↦ ‖p.1.1‖) := hv.norm
    have hpos (p : Disk × unitInterval) : 0 < 1 - epsPath e₁ p.2 := by
      have := (epsPath_mem h0 h1 p.2).2; linarith
    have hepos (p : Disk × unitInterval) : 0 < epsPath e₁ p.2 := (epsPath_mem h0 h1 p.2).1
    refine Continuous.add ?_ ?_
    · exact continuous_const.div (continuous_const.mul (continuous_const.sub he))
        (fun p ↦ by have := hpos p; positivity)
    · refine (continuous_const.sub (continuous_const.mul he)).div
        ((continuous_const.mul (continuous_const.sub he)).mul (hn.max he)) (fun p ↦ ?_)
      have h1 := hpos p
      have h2 : 0 < max ‖p.1.1‖ (epsPath e₁ p.2) :=
        lt_of_lt_of_le (hepos p) (le_max_right _ _)
      positivity
  exact hlam.smul hv

theorem isQuotientMap_prodMap :
    IsQuotientMap (Prod.map projection (id : unitInterval → unitInterval)) := by
  have hc : Continuous (Prod.map projection (id : unitInterval → unitInterval)) :=
    projection_continuous.prodMap continuous_id
  exact hc.isClosedMap.isQuotientMap hc
    (projection_surjective.prodMap Function.surjective_id)

theorem continuous_famMap {e₁ : ℝ} (h0 : 0 < e₁) (h1 : e₁ ≤ 1 / 2) :
    Continuous (fun p : Space × unitInterval ↦
      expandMap (epsPath e₁ p.2) (epsPath_mem h0 h1 p.2) p.1) := by
  apply isQuotientMap_prodMap.continuous_iff.mpr
  exact projection_continuous.comp (continuous_fwdFamily h0 h1)

theorem expandMap_half (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1 / 2) (h : ε = 1 / 2) (y : Space) :
    expandMap ε hε y = y := by
  subst h
  induction y using Quotient.inductionOn with | _ x =>
  change projection (fwd (1 / 2) hε x) = projection x
  have : fwd (1 / 2) hε x = x := by
    apply Subtype.ext
    change lam (1 / 2) ‖x.1‖ • x.1 = x.1
    rw [lam_half, one_smul]
  rw [this]

/-- A motion of the capped polygon expanding the radius-`e₁` disk onto the radius-`1/2`
filling disk. -/
def expandMotion {e₁ : ℝ} (h0 : 0 < e₁) (h1 : e₁ ≤ 1 / 2) : SurfaceCurves.Motion Space :=
  motionOfCompact (fun t ↦ expandMap (epsPath e₁ t) (epsPath_mem h0 h1 t))
    (continuous_famMap h0 h1) (fun t ↦ (expandEquiv _ _).bijective)
    (fun y ↦ expandMap_half _ _ (epsPath_zero e₁) y)

theorem expandMotion_radius {e₁ : ℝ} (h0 : 0 < e₁) (h1 : e₁ ≤ 1 / 2) (y : Space) :
    radius ((expandMotion h0 h1).slice 1 y) ≤ 1 / 2 ↔ radius y ≤ e₁ := by
  have h := radius_expandMap_le (epsPath e₁ 1) (epsPath_mem h0 h1 1) y
  have h' : radius ((expandMotion h0 h1).slice 1 y) =
      radius (expandMap (epsPath e₁ 1) (epsPath_mem h0 h1 1) y) := rfl
  rw [h']
  exact h.trans (by rw [epsPath_one])

end Family

end Topo.CappedTorusBridge.Expand
