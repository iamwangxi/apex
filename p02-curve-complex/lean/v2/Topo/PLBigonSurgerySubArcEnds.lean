import Topo.PLBigonSurgeryCornersData

/-!
# Endpoints of subarcs and isolated exit points

* `subarc_endpoints`: an embedded interval `ℓ` contained in the image of another embedded
  interval `e` is `e '' [x,y]`, its two ends are `e x`, `e y`, and the interior points of
  `[x,y]` correspond to the interior parameters of `ℓ`.
* `exit_isolated_abstract`: if `Z ∩ E = w '' [the integration,the integration]` is covered by finitely many subarcs whose
  relative interiors (or both ends) lie in `interior E`, then the arc `w` is inside `interior E`
  immediately after `the integration` and immediately before `the integration`.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem subarc_endpoints {X : Type*} [TopologicalSpace X] [T2Space X] {e ℓ : C(unitInterval, X)}
    (he : Function.Injective e) (hℓ : Function.Injective ℓ) (hsub : Set.range ℓ ⊆ Set.range e) :
    ∃ x y : unitInterval, x < y ∧ Set.range ℓ = e '' Set.Icc x y ∧
      ((e x = ℓ 0 ∧ e y = ℓ 1) ∨ (e x = ℓ 1 ∧ e y = ℓ 0)) ∧
      ∀ t, x < t → t < y → ∃ s : unitInterval, 0 < s ∧ s < 1 ∧ e t = ℓ s := by
  have hemb : Topology.IsEmbedding e := (e.continuous.isClosedEmbedding he).isEmbedding
  let ρ : Set.range e ≃ₜ unitInterval := hemb.toHomeomorph.symm
  let g : unitInterval → unitInterval := fun t ↦ ρ ⟨ℓ t, hsub ⟨t, rfl⟩⟩
  have hgc : Continuous g := ρ.continuous.comp (ℓ.continuous.subtype_mk _)
  have hge : ∀ t, e (g t) = ℓ t := by
    intro t
    have h := hemb.toHomeomorph.apply_symm_apply ⟨ℓ t, hsub ⟨t, rfl⟩⟩
    exact congrArg Subtype.val h
  have hgi : Function.Injective g := fun s t h ↦ hℓ (by rw [← hge s, ← hge t, h])
  have hz : (0 : unitInterval) < 1 := by
    show (0 : ℝ) < 1
    norm_num
  rcases hgc.strictMono_of_inj hgi with hmono | hanti
  · refine ⟨g 0, g 1, hmono hz, ?_, Or.inl ⟨hge 0, hge 1⟩, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨t, rfl⟩
        exact ⟨g t, ⟨hmono.monotone unitInterval.nonneg', hmono.monotone unitInterval.le_one'⟩,
          hge t⟩
      · rintro _ ⟨t', ht', rfl⟩
        obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 hgc ht'
        exact ⟨s, by rw [← hge s, hs]⟩
    · intro t h1 h2
      obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 hgc ⟨h1.le, h2.le⟩
      refine ⟨s, lt_of_le_of_ne unitInterval.nonneg' ?_, lt_of_le_of_ne unitInterval.le_one' ?_,
        by rw [← hge s, hs]⟩
      · intro h
        rw [← h] at hs
        exact h1.ne hs
      · intro h
        rw [h] at hs
        exact h2.ne' hs
  · refine ⟨g 1, g 0, hanti hz, ?_, Or.inr ⟨hge 1, hge 0⟩, ?_⟩
    · apply Set.Subset.antisymm
      · rintro _ ⟨t, rfl⟩
        exact ⟨g t, ⟨hanti.antitone unitInterval.le_one', hanti.antitone unitInterval.nonneg'⟩,
          hge t⟩
      · rintro _ ⟨t', ht', rfl⟩
        obtain ⟨s, hs⟩ := intermediate_value_univ (1 : unitInterval) 0 hgc ht'
        exact ⟨s, by rw [← hge s, hs]⟩
    · intro t h1 h2
      obtain ⟨s, hs⟩ := intermediate_value_univ (1 : unitInterval) 0 hgc ⟨h1.le, h2.le⟩
      refine ⟨s, lt_of_le_of_ne unitInterval.nonneg' ?_, lt_of_le_of_ne unitInterval.le_one' ?_,
        by rw [← hge s, hs]⟩
      · intro h
        rw [← h] at hs
        exact h2.ne' hs
      · intro h
        rw [h] at hs
        exact h1.ne hs

theorem mem_Icc_of_image {Z : Set Space} (w : SegmentWitness Z) {t0 t1 s : unitInterval}
    (h : w.param s ∈ w.param '' Set.Icc t0 t1) : s ∈ Set.Icc t0 t1 := by
  obtain ⟨u, hu, hus⟩ := h
  rw [w.injective hus] at hu
  exact hu

theorem exit_isolated_abstract {Z E : Set Space} (w : SegmentWitness Z) {t0 t1 : unitInterval}
    (hZE : Z ∩ E = w.param '' Set.Icc t0 t1) (ht01 : t0 ≤ t1)
    (hfr0 : w.param t0 ∈ frontier E) (hfr1 : w.param t1 ∈ frontier E)
    {ι : Type*} (x y : ι → unitInterval)
    (hcov : ∀ t ∈ Set.Icc t0 t1, ∃ i, t ∈ Set.Icc (x i) (y i))
    (hsub : ∀ i, w.param '' Set.Icc (x i) (y i) ⊆ Z ∩ E)
    (hgood : ∀ i, (x i < y i ∧ w.param '' Set.Ioo (x i) (y i) ⊆ interior E) ∨
      (w.param (x i) ∈ interior E ∧ w.param (y i) ∈ interior E)) :
    (∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E) ∧
    (∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E) := by
  have hends : ∀ i, x i ≤ y i → t0 ≤ x i ∧ y i ≤ t1 := by
    intro i hxy
    have h1 : x i ∈ Set.Icc t0 t1 := by
      apply mem_Icc_of_image w
      rw [← hZE]
      exact hsub i ⟨x i, ⟨le_rfl, hxy⟩, rfl⟩
    have h2 : y i ∈ Set.Icc t0 t1 := by
      apply mem_Icc_of_image w
      rw [← hZE]
      exact hsub i ⟨y i, ⟨hxy, le_rfl⟩, rfl⟩
    exact ⟨h1.1, h2.2⟩
  constructor
  · obtain ⟨i, hi⟩ := hcov t0 ⟨le_rfl, ht01⟩
    have hxy : x i ≤ y i := hi.1.trans hi.2
    have hxe : x i = t0 := le_antisymm hi.1 (hends i hxy).1
    rcases hgood i with ⟨hlt, hint⟩ | ⟨hxin, -⟩
    · refine ⟨y i, by rw [← hxe]; exact hlt, fun t ht0 hty ↦ hint ⟨t, ⟨?_, hty⟩, rfl⟩⟩
      rw [hxe]
      exact ht0
    · exfalso
      rw [hxe] at hxin
      exact hfr0.2 hxin
  · obtain ⟨j, hj⟩ := hcov t1 ⟨ht01, le_rfl⟩
    have hxy : x j ≤ y j := hj.1.trans hj.2
    have hye : y j = t1 := le_antisymm (hends j hxy).2 hj.2
    rcases hgood j with ⟨hlt, hint⟩ | ⟨-, hyin⟩
    · refine ⟨x j, by rw [← hye]; exact hlt, fun t htx ht1 ↦ hint ⟨t, ⟨htx, ?_⟩, rfl⟩⟩
      rw [hye]
      exact ht1
    · exfalso
      rw [hye] at hyin
      exact hfr1.2 hyin

end Topo.PLBigonSurgery
