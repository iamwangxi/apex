import Topo.OpenEdgeArcParameters

/-! The interval embedding forces two distinct radial germs in a finite fan. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute

def ray (u : ℂ) (R : ℝ) : Set ℂ := {z | ∃ r ∈ Set.Icc 0 R, z = r • u}

structure TwoBranches {Z : Set Space} {x : Space} (P : InnerParam Z x)
    (j : ℂ → Space) (W : Set Space) where
  step : ℝ
  step_pos : 0 < step
  point : Bool → unitInterval → unitInterval
  point_continuous : ∀ b, Continuous (point b)
  point_formula : ∀ b t, (point b t : ℝ) =
    (P.center : ℝ) + (if b then step else -step) * (t : ℝ)
  point_inner : ∀ b t, point b t ∈ Set.Ioo (0 : unitInterval) 1
  small : ∀ b t, P.param (point b t) ∈ W ∩ Set.range j

theorem innerParam_twoBranches {Z : Set Space} {x : Space} (P : InnerParam Z x)
    {j : ℂ → Space} (hj : IsOpenEmbedding j) (hj0 : j 0 = x)
    {W : Set Space} (hW : IsOpen W) (hxW : x ∈ W) :
    Nonempty (TwoBranches P j W) := by
  have hn := P.param.continuous.continuousAt.preimage_mem_nhds
    ((hW.inter hj.isOpen_range).mem_nhds (show P.param P.center ∈ W ∩ Set.range j by
      rw [P.at_center]; exact ⟨hxW, ⟨0, hj0⟩⟩))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hn
  let c : ℝ := P.center
  have hc0 : 0 < c := P.center_inner.1
  have hc1 : c < 1 := P.center_inner.2
  let d : ℝ := min (ε / 2) (min (c / 2) ((1 - c) / 2))
  have hd : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hdε : d < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdc : d < c := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (by linarith)
  have hd1 : d < 1 - c := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (by linarith)
  let p : Bool → unitInterval → unitInterval := fun b t ↦
    ⟨c + (if b then d else -d) * (t : ℝ), by
      have ht0 := t.2.1
      have ht1 := t.2.2
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> nlinarith⟩
  have hpinner : ∀ b t, p b t ∈ Set.Ioo (0 : unitInterval) 1 := by
    intro b t
    have ht0 := t.2.1
    have ht1 := t.2.2
    cases b <;> change (0 : ℝ) < _ ∧ _ < (1 : ℝ) <;>
      dsimp [p] <;> constructor <;> nlinarith
  refine ⟨{
    step := d
    step_pos := hd
    point := p
    point_continuous := ?_
    point_formula := fun _ _ ↦ rfl
    point_inner := hpinner
    small := ?_ }⟩
  · intro b
    apply Continuous.subtype_mk
    fun_prop
  · intro b t
    apply hb
    change dist (p b t : ℝ) c < ε
    rw [Real.dist_eq]
    change |c + (if b then d else -d) * (t : ℝ) - c| < ε
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg t.2.1]
    have ht := t.2.2
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_pos hd] <;>
      nlinarith

namespace TwoBranches
variable {Z : Set Space} {x : Space} {P : InnerParam Z x} {j : ℂ → Space}
  {W : Set Space} (B : TwoBranches P j W) (hj : IsOpenEmbedding j)

def planar (b : Bool) (t : unitInterval) : ℂ :=
  hj.isEmbedding.toHomeomorph.symm ⟨P.param (B.point b t), (B.small b t).2⟩

theorem planar_continuous (b : Bool) : Continuous (B.planar hj b) :=
  hj.isEmbedding.toHomeomorph.symm.continuous.comp
    ((P.param.continuous.comp (B.point_continuous b)).subtype_mk _)

theorem planar_point (b : Bool) (t : unitInterval) :
    j (B.planar hj b t) = P.param (B.point b t) :=
  congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply _)

theorem point_zero (b : Bool) : B.point b 0 = P.center := by
  apply Subtype.ext
  rw [B.point_formula]
  simp

theorem planar_zero (hj0 : j 0 = x) (b : Bool) : B.planar hj b 0 = 0 := by
  apply hj.injective
  rw [B.planar_point, B.point_zero, P.at_center, hj0]

theorem planar_injective (b : Bool) : Function.Injective (B.planar hj b) := by
  intro s t he
  have hp : B.point b s = B.point b t := P.injective_inner
    (B.point_inner b s) (B.point_inner b t)
    ((B.planar_point hj b s).symm.trans ((congrArg j he).trans (B.planar_point hj b t)))
  have hr := congrArg Subtype.val hp
  rw [B.point_formula, B.point_formula] at hr
  apply Subtype.ext
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr <;>
    nlinarith [B.step_pos]

theorem planar_inter (hj0 : j 0 = x) :
    Set.range (B.planar hj false) ∩ Set.range (B.planar hj true) ⊆ {0} := by
  rintro z ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
  have hp : B.point false s = B.point true t := P.injective_inner
    (B.point_inner false s) (B.point_inner true t)
    ((B.planar_point hj false s).symm.trans
      ((congrArg j (hs.trans ht.symm)).trans (B.planar_point hj true t)))
  have hr := congrArg Subtype.val hp
  rw [B.point_formula, B.point_formula] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  have hs0 : s = 0 := Subtype.ext (by
    change (s : ℝ) = 0
    nlinarith [s.2.1, t.2.1, B.step_pos])
  subst s
  simpa only [Set.mem_singleton_iff, B.planar_zero hj hj0 false] using hs.symm

/-- Compact tails allow the two short parameter branches to account for all
of the original curve in a smaller coordinate ball. -/
theorem local_cover (hj0 : j 0 = x) (hW : IsOpen W) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ z, ‖z‖ ≤ ρ →
      j z ∈ W ∧ (j z ∈ Z ↔
        z ∈ Set.range (B.planar hj false) ∪ Set.range (B.planar hj true)) := by
  let a := B.point false 1
  let b := B.point true 1
  have ha : (a : ℝ) = (P.center : ℝ) - B.step := by
    rw [B.point_formula]; simp; ring
  have hb : (b : ℝ) = (P.center : ℝ) + B.step := by
    rw [B.point_formula]; simp
  let T := P.param '' (Set.Icc 0 a ∪ Set.Icc b 1)
  have hT : IsClosed T := (isCompact_Icc.union isCompact_Icc).image P.param.continuous |>.isClosed
  have hxT : x ∉ T := by
    rintro ⟨t, ht, he⟩
    have ht0 : t = P.center := P.center_fiber t he
    subst t
    rcases ht with ht | ht
    · have hh : (P.center : ℝ) ≤ (a : ℝ) := ht.2
      rw [ha] at hh
      linarith [B.step_pos]
    · have hh : (b : ℝ) ≤ (P.center : ℝ) := ht.1
      rw [hb] at hh
      linarith [B.step_pos]
  have hzW : (0 : ℂ) ∈ j ⁻¹' (W ∩ Tᶜ) := by
    change j 0 ∈ W ∩ Tᶜ
    rw [hj0]
    have hh := (B.small false 0).1
    rw [B.point_zero, P.at_center] at hh
    exact ⟨hh, hxT⟩
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp
    (((hW.inter hT.isOpen_compl).preimage hj.continuous).mem_nhds hzW)
  refine ⟨ε / 2, by linarith, ?_⟩
  intro z hz
  have hzt : j z ∈ W ∩ Tᶜ := hεball (by
    rw [Metric.mem_ball, dist_zero_right]
    linarith)
  refine ⟨hzt.1, ?_⟩
  constructor
  · intro hzZ
    obtain ⟨t, ht⟩ := P.image.symm ▸ hzZ
    have hat : a < t := by
      by_contra hn
      exact hzt.2 ⟨t, Or.inl ⟨bot_le, le_of_not_gt hn⟩, ht⟩
    have htb : t < b := by
      by_contra hn
      exact hzt.2 ⟨t, Or.inr ⟨le_of_not_gt hn, le_top⟩, ht⟩
    by_cases htc : t ≤ P.center
    · let s : unitInterval := ⟨((P.center : ℝ) - (t : ℝ)) / B.step, by
        constructor
        · exact div_nonneg (sub_nonneg.mpr htc) B.step_pos.le
        · apply (div_le_one B.step_pos).mpr
          have hh : (a : ℝ) < (t : ℝ) := hat
          rw [ha] at hh
          linarith⟩
      have hs : B.point false s = t := by
        apply Subtype.ext
        rw [B.point_formula]
        simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp [s]
        field_simp [B.step_pos.ne']
        ring
      exact Or.inl ⟨s, hj.injective (by rw [B.planar_point, hs, ht])⟩
    · let s : unitInterval := ⟨((t : ℝ) - (P.center : ℝ)) / B.step, by
        constructor
        · exact div_nonneg (sub_nonneg.mpr (le_of_not_ge htc)) B.step_pos.le
        · apply (div_le_one B.step_pos).mpr
          have hh : (t : ℝ) < (b : ℝ) := htb
          rw [hb] at hh
          linarith⟩
      have hs : B.point true s = t := by
        apply Subtype.ext
        rw [B.point_formula]
        simp only [↓reduceIte]
        dsimp [s]
        field_simp [B.step_pos.ne']
        ring
      exact Or.inr ⟨s, hj.injective (by rw [B.planar_point, hs, ht])⟩
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> rw [B.planar_point] <;>
      exact P.image.le ⟨_, rfl⟩

end TwoBranches

theorem restrict_radial_germ {γ : unitInterval → ℂ} {R₀ R : ℝ} {u : ℂ}
    (hu : ‖u‖ = 1) (hRR : R ≤ R₀)
    (he : Set.range γ ∩ Metric.closedBall 0 R₀ = ray u R₀) :
    Set.range γ ∩ Metric.closedBall 0 R = ray u R := by
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    have hm : z ∈ ray u R₀ := he ▸ ⟨hz, Metric.closedBall_subset_closedBall hRR hzR⟩
    obtain ⟨r, hr, rfl⟩ := hm
    refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr.1] using hzR
  · rintro ⟨r, hr, rfl⟩
    have hm : r • u ∈ Set.range γ ∩ Metric.closedBall 0 R₀ :=
      he.symm ▸ ⟨r, ⟨hr.1, hr.2.trans hRR⟩, rfl⟩
    refine ⟨hm.1, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hr.1] using hr.2

/-- Finite directions plus the actual arc parametrization give EXACTLY two
rays in a positive-radius ball; no local-flatness premise occurs here. -/
theorem two_ray_germ {Z : Set Space} {x : Space} (P : InnerParam Z x)
    {j : ℂ → Space} (hj : IsOpenEmbedding j) (hj0 : j 0 = x)
    {W : Set Space} (hW : IsOpen W) (hxW : x ∈ W)
    {F : Set ℂ} (hF : F.Finite)
    (hdir : ∀ z, z ≠ 0 → j z ∈ Z ∩ W → direction z ∈ F) :
    ∃ R : ℝ, 0 < R ∧ ∃ u v : ℂ, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ u ≠ v ∧
      ∀ z, ‖z‖ ≤ R → j z ∈ W ∧
        (j z ∈ Z ↔ z ∈ ray u R ∪ ray v R) := by
  obtain ⟨B⟩ := innerParam_twoBranches P hj hj0 hW hxW
  have hfan : ∀ b : Bool, ∃ R : ℝ, 0 < R ∧ ∃ u : ℂ, ‖u‖ = 1 ∧
      Set.range (B.planar hj b) ∩ Metric.closedBall 0 R = ray u R := by
    intro b
    apply finite_fan_radial_germ (B.planar hj b) (B.planar_continuous hj b)
      (B.planar_injective hj b) (B.planar_zero hj hj0 b) F hF
    intro t ht
    have hz : B.planar hj b t ≠ 0 := by
      intro he
      exact ht (B.planar_injective hj b (he.trans (B.planar_zero hj hj0 b).symm))
    apply hdir _ hz
    rw [B.planar_point]
    exact ⟨P.image.le ⟨_, rfl⟩, (B.small b t).1⟩
  choose r hr u hu he using hfan
  obtain ⟨ρ, hρ, hcover⟩ := B.local_cover hj hj0 hW
  let R := min ρ (min (r false) (r true))
  have hR : 0 < R := lt_min hρ (lt_min (hr false) (hr true))
  have hRρ : R ≤ ρ := min_le_left _ _
  have hRr : ∀ b, R ≤ r b := by
    intro b
    cases b
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have heR : ∀ b, Set.range (B.planar hj b) ∩ Metric.closedBall 0 R = ray (u b) R :=
    fun b ↦ restrict_radial_germ (hu b) (hRr b) (he b)
  have huv : u false ≠ u true := by
    intro heq
    have hf : R • u false ∈ Set.range (B.planar hj false) ∩ Metric.closedBall 0 R :=
      (heR false).symm ▸ ⟨R, ⟨hR.le, le_rfl⟩, rfl⟩
    have ht : R • u false ∈ Set.range (B.planar hj true) ∩ Metric.closedBall 0 R := by
      rw [heq]
      exact (heR true).symm ▸ ⟨R, ⟨hR.le, le_rfl⟩, rfl⟩
    have hz : R • u false = 0 := B.planar_inter hj hj0 ⟨hf.1, ht.1⟩
    have hn := congrArg norm hz
    simp only [norm_smul, hu false, mul_one, Real.norm_eq_abs,
      abs_of_pos hR, norm_zero] at hn
    exact hR.ne' hn
  refine ⟨R, hR, u false, u true, hu false, hu true, huv, ?_⟩
  intro z hz
  have hc := hcover z (hz.trans hRρ)
  refine ⟨hc.1, hc.2.trans ?_⟩
  have hzR : z ∈ Metric.closedBall 0 R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  constructor
  · rintro (hf | ht)
    · exact Or.inl ((heR false) ▸ ⟨hf, hzR⟩)
    · exact Or.inr ((heR true) ▸ ⟨ht, hzR⟩)
  · rintro (hf | ht)
    · exact Or.inl (((heR false).symm ▸ hf).1)
    · exact Or.inr (((heR true).symm ▸ ht).1)

end Topo.OpenEdgeFlatness
