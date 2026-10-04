import Topo.PLBigonSurgeryOuterArcs
import Topo.PLBigonSurgerySource

/-!
# The corner pieces of the side `R = range W.right`

The imaginary segment `F([0, pmR i])` of a corner chart is an initial or final segment of `R`;
consequently the part of `R` between the two corner ends meets the corner arcs only in the ends.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The imaginary segment `[0, pmR i]` of the chart disk, parametrized by the unit interval. -/
def imagSegPt (s : unitInterval) : GenusTwo.Disk :=
  dpt (((pmR * (s : ℝ) : ℝ) : ℂ) * Complex.I) (by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg pmR_pos.le s.2.1)]
    have := pmR_lt_one
    have := s.2.2
    nlinarith [pmR_pos])

theorem imagSegPt_val (s : unitInterval) :
    (imagSegPt s).1 = ((pmR * (s : ℝ) : ℝ) : ℂ) * Complex.I := rfl

theorem imagSegPt_norm (s : unitInterval) : ‖(imagSegPt s).1‖ ≤ pmR := by
  rw [imagSegPt_val, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg pmR_pos.le s.2.1)]
  have := s.2.2
  nlinarith [pmR_pos]

theorem imagSegPt_continuous : Continuous imagSegPt := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const

theorem imagSegPt_injective : Function.Injective imagSegPt := by
  intro s t h
  have h1 := congrArg Subtype.val h
  rw [imagSegPt_val, imagSegPt_val] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  have hp := pmR_pos
  apply Subtype.ext
  rcases h2 with h3 | h3
  · exact h3
  · exact absurd h3 hp.ne'

def imagSegArc (F : C(GenusTwo.Disk, Space)) : C(unitInterval, Space) :=
  ⟨fun s ↦ F (imagSegPt s), F.continuous.comp imagSegPt_continuous⟩

theorem imagSegArc_injective {F : C(GenusTwo.Disk, Space)} (hF : Function.Injective F) :
    Function.Injective (imagSegArc F) :=
  fun _ _ h ↦ imagSegPt_injective (hF h)

theorem imagSegArc_zero (F : C(GenusTwo.Disk, Space)) :
    imagSegArc F 0 = F ⟨0, by simp⟩ := by
  show F (imagSegPt 0) = _
  congr 1
  apply Subtype.ext
  rw [imagSegPt_val]
  simp

theorem imagSegArc_one (F : C(GenusTwo.Disk, Space)) : imagSegArc F 1 = outerArc F 1 := by
  show F (imagSegPt 1) = F (outerPt 1)
  congr 1
  apply Subtype.ext
  rw [imagSegPt_val, outerPt_val, outerC_one]
  simp

theorem imagSegArc_mem_right {a b : Arc} {W : EmptyBigon a b} {F : C(GenusTwo.Disk, Space)}
    (hF : CornerChart W F) (s : unitInterval) : imagSegArc F s ∈ Set.range W.right := by
  have hn : ‖(imagSegPt s).1‖ < 1 := (imagSegPt_norm s).trans_lt pmR_lt_one
  refine ((hF.struct (imagSegPt s) hn).2.2).mpr ⟨?_, ?_⟩
  · rw [imagSegPt_val]
    simp
  · rw [imagSegPt_val]
    simp
    exact mul_nonneg pmR_pos.le s.2.1

theorem cornerArc_right_imag {a b : Arc} {W : EmptyBigon a b} {F : C(GenusTwo.Disk, Space)}
    (hF : CornerChart W F) {τ : unitInterval} (h : cornerArc F τ ∈ Set.range W.right) :
    ∃ v, imagSegArc F v = cornerArc F τ := by
  have hn : ‖(cornerPt τ).1‖ < 1 := (cornerC_norm_le τ).trans_lt pmR_lt_one
  obtain ⟨hre, him⟩ := ((hF.struct (cornerPt τ) hn).2.2).mp h
  have hp := pmR_pos
  have hle : (cornerPt τ).1.im ≤ pmR :=
    (Complex.im_le_norm _).trans (cornerC_norm_le τ)
  refine ⟨⟨(cornerPt τ).1.im / pmR, div_nonneg him hp.le, (div_le_one hp).mpr hle⟩, ?_⟩
  show F (imagSegPt _) = F (cornerPt τ)
  congr 1
  apply Subtype.ext
  rw [imagSegPt_val]
  apply Complex.ext
  · simp [hre]
  · simp
    field_simp

theorem right_corner_param {a b : Arc} {W : EmptyBigon a b} {F : C(GenusTwo.Disk, Space)}
    (hF : CornerChart W F) {r0 r1 : unitInterval} (hr0 : W.right r0 = outerArc F 1)
    (hr1 : W.right r1 ∉ Set.range F) :
    ∀ u : unitInterval, W.right (affI r0 r1 u) ∈ Set.range (cornerArc F) →
      affI r0 r1 u = r0 := by
  intro u hu
  obtain ⟨x, y, hxy, hrange, hends, -⟩ := subarc_endpoints (e := W.right) (ℓ := imagSegArc F)
    W.right_embedding (imagSegArc_injective hF.inj) (fun _ ⟨s, hs⟩ ↦ hs ▸ imagSegArc_mem_right hF s)
  -- membership of the point in the imaginary segment
  obtain ⟨τ, hτ⟩ := hu
  obtain ⟨v, hv⟩ := cornerArc_right_imag hF (hτ ▸ Set.mem_range_self _ : cornerArc F τ ∈ Set.range W.right)
  have hmem : W.right (affI r0 r1 u) ∈ W.right '' Set.Icc x y := by
    rw [← hrange]
    exact ⟨v, by rw [hv, hτ]⟩
  have hs : affI r0 r1 u ∈ Set.Icc x y := by
    obtain ⟨s, hs, hs'⟩ := hmem
    rw [← W.right_embedding hs']
    exact hs
  -- the other end of the corner
  have hc0 : F ⟨0, by simp⟩ = W.right 0 ∨ F ⟨0, by simp⟩ = W.right 1 := by
    rcases hF.corner with h | h
    · left; rw [h]; exact W.start
    · right; rw [h]; exact W.finish
  have hF0 : imagSegArc F 0 = F ⟨0, by simp⟩ := imagSegArc_zero F
  have hF1 : imagSegArc F 1 = W.right r0 := by rw [imagSegArc_one, hr0]
  have himg : ∀ t ∈ Set.Icc x y, W.right t ∈ Set.range F := by
    intro t ht
    have : W.right t ∈ Set.range (imagSegArc F) := by
      rw [hrange]
      exact ⟨t, ht, rfl⟩
    obtain ⟨s, hs'⟩ := this
    exact ⟨_, hs'⟩
  have hu1 : ((affI r0 r1 u : unitInterval) : ℝ) = (1 - (u : ℝ)) * r0 + (u : ℝ) * r1 := rfl
  have hu0 := u.2.1
  have hu2 := u.2.2
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- W.right x = F 0, W.right y = Rp
    have hy : y = r0 := W.right_embedding (by rw [h2, hF1])
    have hx : x = 0 := by
      rcases hc0 with h | h
      · exact W.right_embedding (by rw [h1, hF0]; exact h)
      · exfalso
        have : x = 1 := W.right_embedding (by rw [h1, hF0]; exact h)
        have h3 : (1 : unitInterval) < y := this ▸ hxy
        exact absurd h3 (not_lt.mpr unitInterval.le_one')
    have hlt : r0 < r1 := by
      by_contra hnot
      have hle : r1 ≤ r0 := not_lt.mp hnot
      exact hr1 (himg r1 ⟨hx ▸ unitInterval.nonneg', hy ▸ hle⟩)
    have hs2 : affI r0 r1 u ≤ r0 := hy ▸ hs.2
    have hs2' : ((affI r0 r1 u : unitInterval) : ℝ) ≤ r0 := hs2
    have hlt' : (r0 : ℝ) < r1 := hlt
    apply Subtype.ext
    rw [hu1] at hs2' ⊢
    nlinarith
  · -- W.right x = Rp, W.right y = F 0
    have hx : x = r0 := W.right_embedding (by rw [h1, hF1])
    have hy : y = 1 := by
      rcases hc0 with h | h
      · exfalso
        have : y = 0 := W.right_embedding (by rw [h2, hF0]; exact h)
        have h3 : x < 0 := this ▸ hxy
        exact absurd h3 (not_lt.mpr unitInterval.nonneg')
      · exact W.right_embedding (by rw [h2, hF0]; exact h)
    have hlt : r1 < r0 := by
      by_contra hnot
      have hle : r0 ≤ r1 := not_lt.mp hnot
      exact hr1 (himg r1 ⟨hx ▸ hle, hy ▸ unitInterval.le_one'⟩)
    have hs2 : r0 ≤ affI r0 r1 u := hx ▸ hs.1
    have hs2' : (r0 : ℝ) ≤ ((affI r0 r1 u : unitInterval) : ℝ) := hs2
    have hlt' : (r1 : ℝ) < r0 := hlt
    apply Subtype.ext
    rw [hu1] at hs2' ⊢
    nlinarith

end Topo.PLBigonSurgery
