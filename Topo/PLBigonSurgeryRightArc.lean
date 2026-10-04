import Topo.PLBigonSurgeryExitsId

/-!
# Tools for the R-side arc: concatenation of arcs, chart safety for `b`, local arc neighbourhoods
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem concat_arc {X : Type*} [TopologicalSpace X] {f g : C(unitInterval, X)}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : f 1 = g 0)
    (hrange : Set.range f ∩ Set.range g = {f 1}) :
    ∃ h : C(unitInterval, X), Function.Injective h ∧ h 0 = f 0 ∧ h 1 = g 1 ∧
      Set.range h = Set.range f ∪ Set.range g := by
  let P : ℝ → unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one
  have hP : ∀ x : ℝ, ((P x : unitInterval) : ℝ) = max 0 (min 1 x) :=
    fun x ↦ Set.coe_projIcc 0 1 zero_le_one x
  have hv : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ((P x : unitInterval) : ℝ) = x := by
    intro x h0 h1
    rw [hP, min_eq_right h1, max_eq_right h0]
  have hcP : Continuous P := continuous_projIcc
  let H : unitInterval → X := fun t ↦
    if (t : ℝ) ≤ 1 / 2 then f (P (2 * t)) else g (P (2 * t - 1))
  have hP0 : P 0 = 0 := Subtype.ext (by rw [hv 0 le_rfl zero_le_one]; simp)
  have hP1 : P 1 = 1 := Subtype.ext (by rw [hv 1 zero_le_one le_rfl]; simp)
  have hHc : Continuous H := by
    apply Continuous.if_le (f.continuous.comp (hcP.comp (by fun_prop)))
      (g.continuous.comp (hcP.comp (by fun_prop))) continuous_subtype_val continuous_const
    intro t ht
    have h1 : (2 * (t : ℝ)) = 1 := by rw [ht]; norm_num
    have h2 : (2 * (t : ℝ) - 1) = 0 := by rw [ht]; norm_num
    show f (P (2 * (t : ℝ))) = g (P (2 * (t : ℝ) - 1))
    rw [h2, h1, hP0, hP1]
    exact hfg
  have hA : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → H t = f (P (2 * t)) :=
    fun t ht ↦ if_pos ht
  have hB : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → H t = g (P (2 * t - 1)) :=
    fun t ht ↦ if_neg ht
  refine ⟨⟨H, hHc⟩, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    have hst' : H s = H t := hst
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hA s hs, hA t ht] at hst'
      have e1 := hv (2 * (s : ℝ)) (by linarith [s.2.1]) (by linarith)
      have e2 := hv (2 * (t : ℝ)) (by linarith [t.2.1]) (by linarith)
      have h3 := congrArg Subtype.val (hf hst')
      apply Subtype.ext
      change ((P (2 * (s : ℝ)) : unitInterval) : ℝ) = ((P (2 * (t : ℝ)) : unitInterval) : ℝ) at h3
      rw [e1, e2] at h3
      linarith
    · exfalso
      rw [hA s hs, hB t ht] at hst'
      have hmem : f (P (2 * (s : ℝ))) ∈ Set.range f ∩ Set.range g :=
        ⟨⟨_, rfl⟩, ⟨_, hst'.symm⟩⟩
      rw [hrange] at hmem
      have hmem' : f (P (2 * (s : ℝ))) = f 1 := hmem
      have h4 : g (P (2 * (t : ℝ) - 1)) = f 1 := by rw [← hst']; exact hmem'
      rw [hfg] at h4
      have h5 := congrArg Subtype.val (hg h4)
      have h' := not_le.mp ht
      have e2 := hv (2 * (t : ℝ) - 1) (by linarith) (by linarith [t.2.2])
      change ((P (2 * (t : ℝ) - 1) : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) at h5
      rw [e2] at h5
      simp at h5
      linarith
    · exfalso
      rw [hB s hs, hA t ht] at hst'
      have hmem : g (P (2 * (s : ℝ) - 1)) ∈ Set.range f ∩ Set.range g :=
        ⟨⟨_, hst'.symm⟩, ⟨_, rfl⟩⟩
      rw [hrange] at hmem
      have hmem' : g (P (2 * (s : ℝ) - 1)) = f 1 := hmem
      rw [hfg] at hmem'
      have h5 := congrArg Subtype.val (hg hmem')
      have h' := not_le.mp hs
      have e2 := hv (2 * (s : ℝ) - 1) (by linarith) (by linarith [s.2.2])
      change ((P (2 * (s : ℝ) - 1) : unitInterval) : ℝ) = ((0 : unitInterval) : ℝ) at h5
      rw [e2] at h5
      simp at h5
      linarith
    · rw [hB s hs, hB t ht] at hst'
      have h's := not_le.mp hs
      have h't := not_le.mp ht
      have e1 := hv (2 * (s : ℝ) - 1) (by linarith) (by linarith [s.2.2])
      have e2 := hv (2 * (t : ℝ) - 1) (by linarith) (by linarith [t.2.2])
      have h3 := congrArg Subtype.val (hg hst')
      apply Subtype.ext
      change ((P (2 * (s : ℝ) - 1) : unitInterval) : ℝ) =
        ((P (2 * (t : ℝ) - 1) : unitInterval) : ℝ) at h3
      rw [e1, e2] at h3
      linarith
  · show H 0 = f 0
    have h0 : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by simp
    rw [hA 0 h0]
    have : P (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      simp only [Set.Icc.coe_zero, mul_zero]
      exact hP0
    rw [this]
  · show H 1 = g 1
    have h1 : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by simp; norm_num
    rw [hB 1 h1]
    have : P (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
      simp only [Set.Icc.coe_one]
      norm_num
      exact hP1
    rw [this]
  · apply Set.Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · left
        exact ⟨_, (hA t ht).symm⟩
      · right
        exact ⟨_, (hB t ht).symm⟩
    · rintro x (⟨a, rfl⟩ | ⟨c, rfl⟩)
      · have hle : (a : ℝ) / 2 ≤ 1 / 2 := by linarith [a.2.2]
        refine ⟨⟨(a : ℝ) / 2, by linarith [a.2.1], by linarith [a.2.2]⟩, ?_⟩
        show H _ = _
        rw [hA _ hle]
        congr 1
        apply Subtype.ext
        show ((P (2 * ((a : ℝ) / 2)) : unitInterval) : ℝ) = (a : ℝ)
        rw [show 2 * ((a : ℝ) / 2) = (a : ℝ) by ring]
        exact hv _ a.2.1 a.2.2
      · by_cases hc : (c : ℝ) = 0
        · have hc0 : c = 0 := Subtype.ext hc
          refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
          show H _ = _
          rw [hA _ (le_refl _), hc0, ← hfg]
          congr 1
          have : (2 * ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ)) = 1 := by
            show 2 * (1 / 2 : ℝ) = 1
            norm_num
          rw [this, hP1]
        · have hcpos : 0 < (c : ℝ) := lt_of_le_of_ne c.2.1 (Ne.symm hc)
          refine ⟨⟨((c : ℝ) + 1) / 2, by linarith [c.2.1], by linarith [c.2.2]⟩, ?_⟩
          show H _ = _
          have hnle : ¬ (((c : ℝ) + 1) / 2 ≤ 1 / 2) := by
            show ¬ (((c : ℝ) + 1) / 2 ≤ 1 / 2)
            linarith
          rw [hB _ hnle]
          congr 1
          apply Subtype.ext
          show ((P (2 * (((c : ℝ) + 1) / 2) - 1) : unitInterval) : ℝ) = (c : ℝ)
          rw [show 2 * (((c : ℝ) + 1) / 2) - 1 = (c : ℝ) by ring]
          exact hv _ c.2.1 c.2.2

theorem chart_b_safe (hJ : JordanSchoenflies) {a b : Arc} {W : EmptyBigon a b}
    {F : C(GenusTwo.Disk, Space)} (hF : CornerChart W F) {E : Set Space}
    (hKE : closure (F '' pacRegion) ⊆ E) (hRE : Set.range W.right ⊆ E)
    {z : GenusTwo.Disk} (hz : ‖z.1‖ < 1) (hzim : -pmR < z.1.im) :
    ∃ N : Set Space, IsOpen N ∧ F z ∈ N ∧ N ∩ b.1 ⊆ E := by
  let H : Set GenusTwo.Disk := {w | ‖w.1‖ < 1 ∧ -pmR < w.1.im}
  have hH : IsOpen H :=
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  refine ⟨F '' H, corner_image_open hJ hF.inj hH (fun w hw ↦ hw.1), ⟨z, ⟨hz, hzim⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨w, ⟨hwn, hwim⟩, rfl⟩, hwb⟩
  have hre : w.1.re = 0 := (hF.b_axis w).mp hwb
  by_cases hnn : 0 ≤ w.1.im
  · have h1 : F w ∈ Set.range W.right := ((hF.struct w hwn).2.2).mpr ⟨hre, hnn⟩
    exact hRE h1
  · have hnn' : w.1.im < 0 := not_le.mp hnn
    apply hKE
    apply subset_closure
    refine ⟨w, ⟨?_, ?_⟩, rfl⟩
    · have hnorm : ‖w.1‖ = |w.1.im| := by
        have h1 : w.1 = ((w.1.im : ℝ) : ℂ) * Complex.I := by
          apply Complex.ext <;> simp [hre]
        rw [h1, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
        simp
      rw [hnorm, abs_of_neg hnn']
      linarith
    · rintro ⟨_, h⟩
      exact absurd h (not_le.mpr hnn')

end Topo.PLBigonSurgery
