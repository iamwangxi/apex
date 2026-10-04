import Topo.PLBigonSurgeryLocalArc

/-!
# Pieces of the outer arc of a three-quarter corner disk

The outer arc of `K_p` between the exit point `F(-pmR)` (parameter `2/3`) and the corner end
`F(pmR i)` (parameter `1`) lies in the frontier of `E`, in the open tube, and is `b`-safe.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem outerArc_injective {F : C(GenusTwo.Disk, Space)} (hF : Function.Injective F) :
    Function.Injective (outerArc F) := by
  intro s t h
  have h1 : outerPt s = outerPt t := hF h
  exact outerC_injective (congrArg Subtype.val h1)

theorem outerArc_zero (F : C(GenusTwo.Disk, Space)) : outerArc F 0 = realSegArc F 1 := by
  show F (outerPt 0) = F (realSegPt 1)
  congr 1
  apply Subtype.ext
  rw [outerPt_val, outerC_zero, realSegPt_val]
  have h : (-pmR + 2 * pmR * ((1 : unitInterval) : ℝ) : ℝ) = pmR := by
    simp
    ring
  rw [h]

/-- The parameter `2/3` of the outer arc. -/
def twoThirds : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

theorem twoThirds_val : (twoThirds : ℝ) = 2 / 3 := rfl

theorem outerArc_twoThirds (F : C(GenusTwo.Disk, Space)) :
    outerArc F twoThirds = realSegArc F 0 := by
  show F (outerPt twoThirds) = F (realSegPt 0)
  congr 1
  apply Subtype.ext
  rw [outerPt_val, realSegPt_val]
  unfold outerC
  have h1 : (2 * π - 3 * π / 2 * ((twoThirds : unitInterval) : ℝ)) = π := by
    rw [twoThirds_val]
    ring
  rw [h1, Circle.coe_exp]
  have h2 : ((π : ℝ) : ℂ) * Complex.I = π * Complex.I := rfl
  rw [Complex.exp_pi_mul_I]
  simp

theorem outerC_im_nonneg {τ : unitInterval} (h : 2 / 3 ≤ (τ : ℝ)) : 0 ≤ (outerC τ).im := by
  unfold outerC
  rw [Complex.im_ofReal_mul]
  apply mul_nonneg pmR_pos.le
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · have := τ.2.2
    nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

theorem outer_piece_safe (hJ : JordanSchoenflies) {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) {E : Set Space}
    (hKE : closure (F '' pacRegion) ⊆ E) (hRE : Set.range W.right ⊆ E) {τ : unitInterval}
    (h : 2 / 3 ≤ (τ : ℝ)) :
    ∃ N : Set Space, IsOpen N ∧ outerArc F τ ∈ N ∧ N ∩ b.1 ⊆ E := by
  have hn : ‖(outerPt τ).1‖ < 1 := by
    rw [outerPt_val, outerC_norm]
    exact pmR_lt_one
  have him : -pmR < (outerPt τ).1.im := by
    rw [outerPt_val]
    have := outerC_im_nonneg h
    have := pmR_pos
    linarith
  exact chart_b_safe hJ hF hKE hRE hn him

theorem outer_meet_corner {F : C(GenusTwo.Disk, Space)} (hF : Function.Injective F)
    {τ τ' : unitInterval} (h : outerArc F τ = cornerArc F τ') :
    (τ = 0 ∧ outerArc F τ = cornerArc F 0) ∨ (τ = 1 ∧ outerArc F τ = cornerArc F 1) := by
  have h1 : outerPt τ = cornerPt τ' := hF h
  have h2 : cornerC τ' = outerC τ := (congrArg Subtype.val h1).symm
  rcases corner_outer_meet h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · left
    refine ⟨h4, ?_⟩
    rw [h, h3]
  · right
    refine ⟨h4, ?_⟩
    rw [h, h3]

theorem outerArc_mem_frontier {a b : Arc} {W : EmptyBigon a b} {Fp Fq : C(GenusTwo.Disk, Space)}
    {E : Set Space} (hFp : CornerChart W Fp) (hdisj : Disjoint (Set.range Fp) (Set.range Fq))
    (hE : E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion))
    (hEint : interior E = interior W.carrier ∪ interior (closure (Fp '' pacRegion)) ∪
        interior (closure (Fq '' pacRegion)) ∪
        (Set.range (cornerArc Fp) \ {cornerArc Fp 0, cornerArc Fp 1}) ∪
        (Set.range (cornerArc Fq) \ {cornerArc Fq 0, cornerArc Fq 1}))
    (τ : unitInterval) : outerArc Fp τ ∈ frontier E := by
  have hEc : IsClosed E := by
    rw [hE]
    exact (W.patch.closed.union isClosed_closure).union isClosed_closure
  have hxfr : outerArc Fp τ ∈ frontier (closure (Fp '' pacRegion)) := by
    rw [hFp.frontier_K]
    exact Or.inr ⟨τ, rfl⟩
  have hxK : outerArc Fp τ ∈ closure (Fp '' pacRegion) := isClosed_closure.frontier_subset hxfr
  have hxE : outerArc Fp τ ∈ E := by
    rw [hE]
    exact Or.inl (Or.inr hxK)
  rw [hEc.frontier_eq]
  refine ⟨hxE, ?_⟩
  rw [hEint]
  have hxrange : outerArc Fp τ ∈ Set.range Fp := closure_pac_subset_range Fp hxK
  have hends : ∀ τ' : unitInterval, outerArc Fp τ = cornerArc Fp τ' →
      outerArc Fp τ ∈ frontier W.carrier := by
    intro τ' h
    rcases outer_meet_corner hFp.inj h with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [h1, W.boundary]
      -- cornerArc Fp 0 = Fp (pmR) lies on the left side
      left
      have hn : ‖(cornerPt 0).1‖ < 1 := by
        rw [cornerPt_val, cornerC_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos pmR_pos]
        exact pmR_lt_one
      exact ((hFp.struct (cornerPt 0) hn).2.1).mpr ⟨by rw [cornerPt_val, cornerC_zero]; simp,
        by rw [cornerPt_val, cornerC_zero]; simpa using pmR_pos.le⟩
    · rw [h1, W.boundary]
      right
      have hn : ‖(cornerPt 1).1‖ < 1 := by
        rw [cornerPt_val, cornerC_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, abs_of_pos pmR_pos]
        exact pmR_lt_one
      exact ((hFp.struct (cornerPt 1) hn).2.2).mpr ⟨by rw [cornerPt_val, cornerC_one]; simp,
        by rw [cornerPt_val, cornerC_one]; simpa using pmR_pos.le⟩
  rintro ((((h | h) | h) | h) | h)
  · -- interior of W
    have hW : outerArc Fp τ ∈ closure (Fp '' pacRegion) ∩ W.carrier := ⟨hxK, interior_subset h⟩
    rw [hFp.K_inter_W] at hW
    obtain ⟨τ', hτ'⟩ := hW
    have := hends τ' hτ'.symm
    exact this.2 h
  · exact hxfr.2 h
  · have := closure_pac_subset_range Fq (interior_subset h)
    exact Set.disjoint_left.mp hdisj hxrange this
  · obtain ⟨⟨τ', hτ'⟩, hne⟩ := h
    rcases outer_meet_corner hFp.inj hτ'.symm with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hne (Or.inl h1)
    · exact hne (Or.inr h1)
  · obtain ⟨⟨τ', hτ'⟩, -⟩ := h
    have : outerArc Fp τ ∈ Set.range Fq := by
      rw [← hτ']
      exact ⟨cornerPt τ', rfl⟩
    exact Set.disjoint_left.mp hdisj hxrange this

end Topo.PLBigonSurgery
