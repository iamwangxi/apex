import Topo.PLBigonSurgerySpectatorIntervals

/-! A compact unmarked surgery region has an interval window on a based embedded circle. -/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem circle_interval_window {Z E : Set Space} (w : CircleWitness Z)
    (hE : IsClosed E) (hEm : Disjoint E marks) :
    ∃ (A : Set Space) (e : IntervalWitness A) (V : Set Space),
      IsOpen V ∧ E ⊆ V ∧ Z ∩ V ⊆ A ∧ A ⊆ Z ∧ e.param 0 ∉ E ∧ e.param 1 ∉ E := by
  let K : Set Circle := w.param ⁻¹' E
  have hK : IsClosed K := hE.preimage w.continuous
  have h1 : (1 : Circle) ∉ K := by
    intro h
    exact Set.disjoint_left.mp hEm h (w.based ▸ Set.mem_range_self w.base)
  obtain ⟨n, -, hn⟩ := Circle.hasBasis_centeredArc_div_two_pow.mem_iff.mp
    (hK.isOpen_compl.mem_nhds h1)
  let r : ℝ := π / 2 ^ (n + 1)
  let δ : ℝ := r / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrπ : r ≤ π := by
    dsimp [r]
    exact div_le_self pi_nonneg (one_le_pow₀ (by norm_num))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ < r := by dsimp [δ]; linarith
  have hδπ : δ < π := hδr.trans_le hrπ
  let B : Set Circle := Circle.exp '' Set.Icc (-δ) δ
  have hB : IsClosed B := (isCompact_Icc.image Circle.exp.continuous).isClosed
  have hBK : B ⊆ Kᶜ := by
    rintro z ⟨t, ht, rfl⟩
    apply hn
    exact ⟨t, (abs_le.mpr ht).trans_lt hδr, rfl⟩
  let V : Set Space := (w.param '' B)ᶜ
  have hV : IsOpen V := (hB.isCompact.image w.continuous).isClosed.isOpen_compl
  have hEV : E ⊆ V := by
    intro x hx
    rintro ⟨z, hz, rfl⟩
    exact hBK hz hx
  let α : C(unitInterval, ℝ) :=
    ⟨fun t ↦ (1 - (t : ℝ)) * δ + (t : ℝ) * (2 * π - δ), by fun_prop⟩
  have hα0 : α 0 = δ := by simp [α]
  have hα1 : α 1 = 2 * π - δ := by simp [α]
  have hαmem : ∀ t, α t ∈ Set.Icc δ (2 * π - δ) := by
    intro t
    change δ ≤ (1 - (t : ℝ)) * δ + (t : ℝ) * (2 * π - δ) ∧
      (1 - (t : ℝ)) * δ + (t : ℝ) * (2 * π - δ) ≤ 2 * π - δ
    constructor <;> nlinarith [t.2.1, t.2.2]
  have hαi : Function.Injective α := by
    intro s t h
    change (1 - (s : ℝ)) * δ + (s : ℝ) * (2 * π - δ) =
      (1 - (t : ℝ)) * δ + (t : ℝ) * (2 * π - δ) at h
    apply Subtype.ext
    have hz : ((s : ℝ) - t) * (π - δ) = 0 := by nlinarith
    exact (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hδπ).ne' |> sub_eq_zero.mp
  let e : C(unitInterval, Space) :=
    ⟨fun t ↦ w.param (Circle.exp (α t)),
      w.continuous.comp (Circle.exp.continuous.comp α.continuous)⟩
  have hei : Function.Injective e := by
    intro s t h
    apply hαi
    exact Circle.exp_injOn_Icc (by linarith : (2 * π - δ) - δ < 2 * π)
      (hαmem s) (hαmem t) (w.injective h)
  have he0 : e 0 ∉ E := by
    intro h
    have hz : Circle.exp δ ∈ K := by
      change w.param (Circle.exp (α 0)) ∈ E at h
      change w.param (Circle.exp δ) ∈ E
      rwa [hα0] at h
    exact hBK ⟨δ, ⟨by linarith, le_rfl⟩, rfl⟩ hz
  have hexp : Circle.exp (2 * π - δ) = Circle.exp (-δ) := by
    rw [show 2 * π - δ = -δ + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have he1 : e 1 ∉ E := by
    intro h
    have hz : Circle.exp (-δ) ∈ K := by
      change w.param (Circle.exp (α 1)) ∈ E at h
      change w.param (Circle.exp (-δ)) ∈ E
      rwa [hα1, hexp] at h
    exact hBK ⟨-δ, ⟨le_rfl, by linarith⟩, rfl⟩ hz
  refine ⟨Set.range e, ⟨e, e.continuous, hei, rfl⟩, V, hV, hEV, ?_, ?_, he0, he1⟩
  · rintro x ⟨hxZ, hxV⟩
    rw [← w.image] at hxZ
    obtain ⟨z, rfl⟩ := hxZ
    have hzB : z ∉ B := fun hz ↦ hxV ⟨z, hz, rfl⟩
    have ha : δ < |Complex.arg (z : ℂ)| := by
      by_contra h
      apply hzB
      exact ⟨Complex.arg (z : ℂ), abs_le.mp (not_lt.mp h), Circle.exp_arg z⟩
    obtain ⟨β, hβ, hβz⟩ : ∃ β : ℝ, β ∈ Set.Icc δ (2 * π - δ) ∧ Circle.exp β = z := by
      by_cases hs : 0 ≤ Complex.arg (z : ℂ)
      · refine ⟨Complex.arg (z : ℂ), ⟨?_, ?_⟩, Circle.exp_arg z⟩
        · rw [abs_of_nonneg hs] at ha; exact ha.le
        · have := Complex.arg_le_pi (z : ℂ); linarith
      · have hs' : Complex.arg (z : ℂ) < 0 := not_le.mp hs
        refine ⟨Complex.arg (z : ℂ) + 2 * π, ⟨?_, ?_⟩, ?_⟩
        · have := Complex.neg_pi_lt_arg (z : ℂ); linarith
        · rw [abs_of_neg hs'] at ha; linarith
        · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 α.continuous
      (by rw [hα0, hα1]; exact hβ)
    exact ⟨t, by change w.param (Circle.exp (α t)) = _; rw [ht, hβz]⟩
  · rintro x ⟨t, rfl⟩
    rw [← w.image]
    exact Set.mem_range_self _

theorem arc_interval_window (a : Arc) {E : Set Space} (hE : IsClosed E)
    (hEm : Disjoint E marks) :
    ∃ (A : Set Space) (e : IntervalWitness A) (V : Set Space),
      IsOpen V ∧ E ⊆ V ∧ a.1 ∩ V ⊆ A ∧ A ⊆ a.1 ∧ e.param 0 ∉ E ∧ e.param 1 ∉ E := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    refine ⟨a.1, ⟨w.param, w.continuous, w.injective, w.image⟩, Set.univ,
      isOpen_univ, Set.subset_univ _, Set.inter_subset_left, Set.Subset.rfl, ?_, ?_⟩
    · intro hx
      apply Set.disjoint_left.mp hEm hx
      change w.param 0 ∈ marks
      rw [w.start]
      exact Set.mem_range_self w.first
    · intro hx
      apply Set.disjoint_left.mp hEm hx
      change w.param 1 ∈ marks
      rw [w.finish]
      exact Set.mem_range_self w.last
  · obtain ⟨w⟩ := hc
    exact circle_interval_window w hE hEm

end Topo.PLBigonSurgery.G2
