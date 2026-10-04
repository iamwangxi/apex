import Topo.ArcSurgerySidePositiveBands
import Topo.ArcSurgeryHalfWindowMotion

/-! Supported matching of two actual normal prefixes in a common disk.
The original raw and old obstacle remain pointwise fixed throughout. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.NormalMatch
open ClassicalInputs HatcherSurgery Topo.PLBigonSurgery

theorem align (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    {W R A : Set Space} (P : DiskPatch W) (hm : Disjoint W marks)
    (hR : Disjoint R (interior W)) (hOld : Disjoint A (interior W))
    (g₁ g₂ : C(unitInterval, Space)) (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hstart : g₁ 0 = g₂ 0) (h0 : g₁ 0 ∈ frontier W) (h1₁ : g₁ 1 ∉ W) (h1₂ : g₂ 1 ∉ W)
    (hentry₁ : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g₁ t ∈ interior W)
    (hentry₂ : ∃ ε : unitInterval, 0 < ε ∧ ∀ t, 0 < t → t < ε → g₂ t ∈ interior W) :
    ∃ τ₁ τ₂ : unitInterval, 0 < τ₁ ∧ 0 < τ₂ ∧
      ∃ ℓ : C(unitInterval, Space), ∃ H : AmbientIsotopy marks,
        Function.Injective ℓ ∧ ℓ 0 = g₁ 0 ∧ Set.range ℓ ⊆ W ∧
        (∀ t x, x ∉ W → H.slice t x = x) ∧
        (∀ t x, x ∈ frontier W → H.slice t x = x) ∧
        (∀ t x, x ∈ R ∪ A → H.slice t x = x) ∧
        (H.slice 1 '' (g₁ '' Set.Icc (0 : unitInterval) τ₁)) ∩
          (g₂ '' Set.Icc (0 : unitInterval) τ₂) = Set.range ℓ ∧
        Disjoint (Set.range ℓ \ {ℓ 0, ℓ 1}) (R ∪ A) := by
  obtain ⟨τ₁, hτ₁, e₁, he₁0, _, he₁image⟩ :=
    HalfWindow.proper_prefix_of_entry P g₁ hg₁ h0 h1₁ hentry₁
  obtain ⟨τ₂, hτ₂, e₂, he₂0, _, he₂image⟩ :=
    HalfWindow.proper_prefix_of_entry P g₂ hg₂ (hstart ▸ h0) h1₂ hentry₂
  let j : ClosedDisc → Space := fun z ↦ (P.chart z).1
  have hji : Function.Injective j := Subtype.val_injective.comp P.chart.injective
  have hjc : Continuous j := continuous_subtype_val.comp P.chart.continuous
  have he₁ : j '' Set.range e₁.param = g₁ '' Set.Icc (0 : unitInterval) τ₁ := by
    change (Subtype.val ∘ P.chart) '' Set.range e₁.param = _
    rw [Set.image_comp]
    exact he₁image
  have he₂ : j '' Set.range e₂.param = g₂ '' Set.Icc (0 : unitInterval) τ₂ := by
    change (Subtype.val ∘ P.chart) '' Set.range e₂.param = _
    rw [Set.image_comp]
    exact he₂image
  have hsame : e₁.param 0 = e₂.param 0 := hji (he₁0.trans (hstart.trans he₂0.symm))
  have hchosen : ∃ h : ClosedDisc ≃ₜ ClosedDisc, ∃ θ : unitInterval,
      0 < θ ∧ (∀ z ∈ discBoundary, h z = z) ∧
      (h '' Set.range e₁.param) ∩ Set.range e₂.param = e₂.param '' Set.Icc 0 θ := by
    by_cases hend : e₁.param 1 = e₂.param 1
    · obtain ⟨h, hfix, hmap⟩ := hS e₁ e₂ hsame hend
      have he : h '' Set.range e₁.param = Set.range e₂.param := by
        rw [← Set.range_comp]
        congr 1
        funext s
        exact hmap s
      have hi : Set.Icc (0 : unitInterval) 1 = Set.univ := by
        ext s
        simp only [Set.mem_Icc, Set.mem_univ, iff_true]
        exact s.2
      refine ⟨h, 1, by norm_num, hfix, ?_⟩
      rw [he, Set.inter_self, hi, Set.image_univ]
    · obtain ⟨h, hfix, _, hmeet⟩ := Connection.align_to_proper_prefix_controlled hS e₂ e₁ hsame.symm
      exact ⟨h, mid, by change (0 : ℝ) < 1 / 2; norm_num, hfix, hmeet hend⟩
  obtain ⟨h, θ, hθ, hfix, hmeet⟩ := hchosen
  obtain ⟨H, hout, hbdry, hrealize⟩ := HalfWindow.realize_disk_homeomorph hA P hm h hfix
  let ℓ : C(unitInterval, Space) :=
    ⟨fun s ↦ j (e₂.param (affI 0 θ s)), hjc.comp
      (e₂.param.continuous.comp (affI_continuous 0 θ))⟩
  have hℓi : Function.Injective ℓ := hji.comp (e₂.injective.comp (affI_injective hθ))
  have hℓ0 : ℓ 0 = g₁ 0 := by
    change j (e₂.param (affI 0 θ 0)) = _
    rw [affI_zero]
    exact he₂0.trans hstart.symm
  have hℓW : Set.range ℓ ⊆ W := by
    rintro y ⟨s, rfl⟩
    exact (P.chart (e₂.param (affI 0 θ s))).2
  have hℓimage : Set.range ℓ = j '' (e₂.param '' Set.Icc (0 : unitInterval) θ) := by
    apply Set.Subset.antisymm
    · rintro y ⟨s, rfl⟩
      exact ⟨e₂.param (affI 0 θ s), ⟨affI 0 θ s, affI_mem_Icc hθ.le s, rfl⟩, rfl⟩
    · rintro y ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨s, hs⟩ := affI_surj hθ hu
      exact ⟨s, by change j (e₂.param (affI 0 θ s)) = j (e₂.param u); rw [hs]⟩
  have hmove := HalfWindow.disk_motion_image P H h hrealize (Set.range e₁.param)
  have hphysical : (H.slice 1 '' (g₁ '' Set.Icc (0 : unitInterval) τ₁)) ∩
      (g₂ '' Set.Icc (0 : unitInterval) τ₂) = Set.range ℓ := by
    rw [← he₁, ← he₂, hmove, ← Set.image_inter hji, hmeet, ← hℓimage]
  have hguard : Disjoint (R ∪ A) (interior W) := by
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) hi
    · exact Set.disjoint_left.mp hR hx hi
    · exact Set.disjoint_left.mp hOld hx hi
  have hkeep : ∀ t x, x ∈ R ∪ A → H.slice t x = x := by
    intro t x hx
    by_cases hxW : x ∈ W
    · apply hbdry t x
      rw [P.closed.frontier_eq]
      exact ⟨hxW, fun hi ↦ Set.disjoint_left.mp hguard hx hi⟩
    · exact hout t x hxW
  have hℓfree : Disjoint (Set.range ℓ \ {ℓ 0, ℓ 1}) (R ∪ A) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨⟨s, rfl⟩, hn⟩ hobs
    have hs0 : s ≠ 0 := fun he ↦ hn (Or.inl (by rw [he]))
    have hs1 : s ≠ 1 := fun he ↦ hn (Or.inr (Set.mem_singleton_iff.mpr (congrArg ℓ he)))
    have hst := affI_lt hθ (unitInterval.pos_iff_ne_zero.mpr hs0)
      (unitInterval.lt_one_iff_ne_one.mpr hs1)
    have hu0 : affI 0 θ s ≠ 0 := hst.1.ne'
    have hu1 : affI 0 θ s ≠ 1 := (hst.2.trans_le θ.2.2).ne
    have hz : e₂.param (affI 0 θ s) ∈ discInside := by
      have hnot : e₂.param (affI 0 θ s) ∉ discBoundary := by
        intro hb
        rcases (e₂.boundary_exact _).mp hb with hb | hb
        · exact hu0 hb
        · exact hu1 hb
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp (e₂.param (affI 0 θ s)).2) hnot
    have hi : ℓ s ∈ interior W := by
      rw [← P.inside]
      exact ⟨P.chart (e₂.param (affI 0 θ s)),
        ⟨e₂.param (affI 0 θ s), hz, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hguard hobs hi
  exact ⟨τ₁, τ₂, hτ₁, hτ₂, ℓ, H, hℓi, hℓ0, hℓW, hout, hbdry, hkeep, hphysical, hℓfree⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.NormalMatch
