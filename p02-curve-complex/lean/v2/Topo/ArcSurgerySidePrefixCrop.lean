import Topo.ArcSurgerySideThin

/-! Real small common normal prefixes, and protected tubes of compact feet. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.PrefixCrop
open ClassicalInputs Topo.PLBigonSurgery

theorem initial_subarc (g k : C(unitInterval, Space)) (hg : Function.Injective g)
    (hk : Function.Injective k) (hkg : Set.range k ⊆ Set.range g) (h0 : k 0 = g 0)
    {ε : unitInterval} (havoid : Set.range k ⊆ (g '' Set.Icc ε 1)ᶜ) :
    ∃ a : unitInterval, 0 < a ∧ a < ε ∧ Set.range k = g '' Set.Icc 0 a := by
  obtain ⟨x, y, hxy, himage, hends, _⟩ := subarc_endpoints hg hk hkg
  rcases hends with he | he
  · have hx : x = 0 := hg (he.1.trans h0)
    have hy : y < ε := by
      by_contra hn
      exact havoid (Set.mem_range_self 1) ⟨y, ⟨not_lt.mp hn, y.2.2⟩, he.2⟩
    rw [hx] at hxy himage
    exact ⟨y, hxy, hy, himage⟩
  · have hy : y = 0 := hg (he.2.trans h0)
    exact False.elim ((hy ▸ hxy).not_ge x.2.1)

theorem short_common_prefix (g₁ g₂ k : C(unitInterval, Space))
    (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂) (hk : Function.Injective k)
    (h0₁ : k 0 = g₁ 0) (h0₂ : k 0 = g₂ 0)
    (hkg : Set.range k ⊆ Set.range g₁ ∩ Set.range g₂)
    {ε₁ ε₂ : unitInterval} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ γ : C(unitInterval, Space), ∃ a b : unitInterval,
      Function.Injective γ ∧ γ 0 = g₁ 0 ∧ 0 < a ∧ a < ε₁ ∧ 0 < b ∧ b < ε₂ ∧
      Set.range γ = g₁ '' Set.Icc 0 a ∧ Set.range γ = g₂ '' Set.Icc 0 b := by
  let T₁ := g₁ '' Set.Icc ε₁ 1
  let T₂ := g₂ '' Set.Icc ε₂ 1
  have hT₁ : IsClosed T₁ := (isCompact_Icc.image g₁.continuous).isClosed
  have hT₂ : IsClosed T₂ := (isCompact_Icc.image g₂.continuous).isClosed
  have hnot₁ : k 0 ∉ T₁ := by
    rintro ⟨u, hu, he⟩
    have hu0 : u = 0 := hg₁ (he.trans h0₁)
    exact hε₁.not_ge (hu.1.trans_eq hu0)
  have hnot₂ : k 0 ∉ T₂ := by
    rintro ⟨u, hu, he⟩
    have hu0 : u = 0 := hg₂ (he.trans h0₂)
    exact hε₂.not_ge (hu.1.trans_eq hu0)
  let U := (T₁ ∪ T₂)ᶜ
  have hU : IsOpen U := (hT₁.union hT₂).isOpen_compl
  have hkU : k 0 ∈ U := fun h ↦ h.elim hnot₁ hnot₂
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hU.preimage k.continuous) 0 hkU
  let δ : unitInterval := ⟨min (r / 2) (1 / 2),
    (lt_min (by linarith) (by norm_num)).le, (min_le_right _ _).trans (by norm_num)⟩
  have hδ : 0 < δ := by
    change (0 : ℝ) < min (r / 2) (1 / 2)
    exact lt_min (by linarith) (by norm_num)
  have hsmall : ∀ u : unitInterval, u ≤ δ → k u ∈ U := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist (u : ℝ) 0 < r
    rw [Real.dist_eq, sub_zero, abs_of_nonneg u.2.1]
    have hu' : (u : ℝ) ≤ min (r / 2) (1 / 2) := hu
    exact hu'.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let γ : C(unitInterval, Space) :=
    ⟨fun u ↦ k (affI 0 δ u), k.continuous.comp (affI_continuous 0 δ)⟩
  have hγ : Function.Injective γ := hk.comp (affI_injective hδ)
  have hγ0 : γ 0 = k 0 := by change k (affI 0 δ 0) = _; rw [affI_zero]
  have hγkg : Set.range γ ⊆ Set.range g₁ ∩ Set.range g₂ := by
    rintro y ⟨u, rfl⟩
    exact hkg (Set.mem_range_self (affI 0 δ u))
  have hγU : Set.range γ ⊆ U := by
    rintro y ⟨u, rfl⟩
    exact hsmall _ (affI_mem_Icc hδ.le u).2
  obtain ⟨a, ha, hae, hga⟩ := initial_subarc g₁ γ hg₁ hγ
    (fun y hy ↦ (hγkg hy).1) (hγ0.trans h0₁) (fun y hy ht ↦ hγU hy (Or.inl ht))
  obtain ⟨b, hb, hbe, hgb⟩ := initial_subarc g₂ γ hg₂ hγ
    (fun y hy ↦ (hγkg hy).2) (hγ0.trans h0₂) (fun y hy ht ↦ hγU hy (Or.inr ht))
  exact ⟨γ, a, b, hγ, hγ0.trans h0₁, ha, hae, hb, hbe, hga, hgb⟩

theorem protected_tubes {C₁ C₂ N : Set Space} (hC₁ : IsClosed C₁) (hC₂ : IsClosed C₂)
    (hN : IsOpen N) (hmeet : C₁ ∩ C₂ ⊆ N) :
    ∃ U₁ U₂ : Set Space, IsOpen U₁ ∧ IsOpen U₂ ∧ C₁ ⊆ U₁ ∧ C₂ ⊆ U₂ ∧ U₁ ∩ U₂ ⊆ N := by
  have hdis : Disjoint (C₁ \ N) (C₂ \ N) :=
    Set.disjoint_left.mpr (fun x hx₁ hx₂ ↦ hx₁.2 (hmeet ⟨hx₁.1, hx₂.1⟩))
  obtain ⟨V₁, V₂, hV₁, hV₂, hCV₁, hCV₂, hd⟩ :=
    normal_separation (hC₁.sdiff hN) (hC₂.sdiff hN) hdis
  refine ⟨N ∪ V₁, N ∪ V₂, hN.union hV₁, hN.union hV₂, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hn : x ∈ N
    · exact Or.inl hn
    · exact Or.inr (hCV₁ ⟨hx, hn⟩)
  · intro x hx
    by_cases hn : x ∈ N
    · exact Or.inl hn
    · exact Or.inr (hCV₂ ⟨hx, hn⟩)
  · rintro x ⟨hx₁ | hx₁, hx₂ | hx₂⟩
    · exact hx₁
    · exact hx₁
    · exact hx₂
    · exact False.elim (Set.disjoint_left.mp hd hx₁ hx₂)

end Topo.MarkedSphere.ArcSurgeryTaskSide.PrefixCrop
