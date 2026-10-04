import Topo.PLBigonSurgeryRightArc

/-!
# Local structure of an arc or loop around an interior point of an embedded subinterval

If `e` is an embedded interval inside the arc (or loop) `b` and `0 < s < 1`, then `e s` has an open
neighbourhood `N` in the sphere with `b ∩ N ⊆ range e`.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem local_arc_nbhd_segment {Z : Set Space} (w : SegmentWitness Z) {e : C(unitInterval, Space)}
    (he : Function.Injective e) (hsub : Set.range e ⊆ Z) {s : unitInterval} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ N : Set Space, IsOpen N ∧ e s ∈ N ∧ Z ∩ N ⊆ Set.range e := by
  let e' : C(unitInterval, Space) := ⟨w.param, w.continuous⟩
  have hemb : Topology.IsEmbedding e' := (e'.continuous.isClosedEmbedding w.injective).isEmbedding
  have he'range : Set.range e' = Z := w.image
  have hsub' : Set.range e ⊆ Set.range e' := by
    rw [he'range]
    exact hsub
  let ρ : Set.range e' ≃ₜ unitInterval := hemb.toHomeomorph.symm
  let g : unitInterval → unitInterval := fun t ↦ ρ ⟨e t, hsub' ⟨t, rfl⟩⟩
  have hgc : Continuous g := ρ.continuous.comp (e.continuous.subtype_mk _)
  have hge : ∀ t, e' (g t) = e t := by
    intro t
    have h := hemb.toHomeomorph.apply_symm_apply ⟨e t, hsub' ⟨t, rfl⟩⟩
    exact congrArg Subtype.val h
  have hgi : Function.Injective g := fun s t h ↦ he (by rw [← hge s, ← hge t, h])
  have hz : (0 : unitInterval) < 1 := by
    show (0 : ℝ) < 1
    norm_num
  obtain ⟨lo, hi, hmid, hivt⟩ : ∃ lo hi : unitInterval,
      (∀ t, 0 < t → t < 1 → lo < g t ∧ g t < hi) ∧ (∀ u, lo < u → u < hi → ∃ t, g t = u) := by
    rcases hgc.strictMono_of_inj hgi with hmono | hanti
    · refine ⟨g 0, g 1, fun t h0 h1 ↦ ⟨hmono h0, hmono h1⟩, fun u h1 h2 ↦ ?_⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hgc ⟨h1.le, h2.le⟩
      exact ⟨t, ht⟩
    · refine ⟨g 1, g 0, fun t h0 h1 ↦ ⟨hanti h1, hanti h0⟩, fun u h1 h2 ↦ ?_⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hgc ⟨h1.le, h2.le⟩
      exact ⟨t, ht⟩
  let K : Set unitInterval := Set.Iic lo ∪ Set.Ici hi
  have hK : IsClosed K := isClosed_Iic.union isClosed_Ici
  have hKc : IsClosed (e' '' K) := (hK.isCompact.image e'.continuous).isClosed
  refine ⟨(e' '' K)ᶜ, hKc.isOpen_compl, ?_, ?_⟩
  · rw [← hge s]
    rintro ⟨u, hu, hue⟩
    have h1 : u = g s := hemb.injective hue
    rw [h1] at hu
    obtain ⟨h2, h3⟩ := hmid s hs0 hs1
    rcases hu with h | h
    · exact absurd (Set.mem_Iic.mp h) (not_le.mpr h2)
    · exact absurd (Set.mem_Ici.mp h) (not_le.mpr h3)
  · rintro z ⟨hzZ, hzN⟩
    rw [← he'range] at hzZ
    obtain ⟨u, rfl⟩ := hzZ
    have hu : u ∉ K := fun hu ↦ hzN ⟨u, hu, rfl⟩
    have h2 : lo < u ∧ u < hi := by
      simp only [K, Set.mem_union, Set.mem_Iic, Set.mem_Ici, not_or, not_le] at hu
      exact hu
    obtain ⟨t, ht⟩ := hivt u h2.1 h2.2
    exact ⟨t, by rw [← hge t, ht]⟩

theorem local_arc_nbhd_loop {Z : Set Space} (c : CircleWitness Z) {e : C(unitInterval, Space)}
    (he : Function.Injective e) (hsub : Set.range e ⊆ Z) {s : unitInterval} (hs0 : 0 < s)
    (hs1 : s < 1) :
    ∃ N : Set Space, IsOpen N ∧ e s ∈ N ∧ Z ∩ N ⊆ Set.range e := by
  let c' : C(Circle, Space) := ⟨c.param, c.continuous⟩
  have hemb : Topology.IsEmbedding c' := (c'.continuous.isClosedEmbedding c.injective).isEmbedding
  have hrange : Set.range c' = Z := c.image
  have hsub' : Set.range e ⊆ Set.range c' := by
    rw [hrange]
    exact hsub
  let ρ : Set.range c' ≃ₜ Circle := hemb.toHomeomorph.symm
  let ε : C(unitInterval, Circle) :=
    ⟨fun t ↦ ρ ⟨e t, hsub' ⟨t, rfl⟩⟩, ρ.continuous.comp (e.continuous.subtype_mk _)⟩
  have hεe : ∀ t, c' (ε t) = e t := by
    intro t
    have h := hemb.toHomeomorph.apply_symm_apply ⟨e t, hsub' ⟨t, rfl⟩⟩
    exact congrArg Subtype.val h
  have hεi : Function.Injective ε := fun s t h ↦ he (by rw [← hεe s, ← hεe t, h])
  obtain ⟨ψ, hψ, hψe, -⟩ := arc_in_circle ε hεi
  have hz : (0 : unitInterval) < 1 := by
    show (0 : ℝ) < 1
    norm_num
  obtain ⟨lo, hi, hmid, hivt⟩ : ∃ lo hi : ℝ,
      (∀ t, 0 < t → t < 1 → lo < ψ t ∧ ψ t < hi) ∧ (∀ u, lo < u → u < hi → ∃ t, ψ t = u) := by
    rcases hψ with hmono | hanti
    · refine ⟨ψ 0, ψ 1, fun t h0 h1 ↦ ⟨hmono h0, hmono h1⟩, fun u h1 h2 ↦ ?_⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 ψ.continuous ⟨h1.le, h2.le⟩
      exact ⟨t, ht⟩
    · refine ⟨ψ 1, ψ 0, fun t h0 h1 ↦ ⟨hanti h1, hanti h0⟩, fun u h1 h2 ↦ ?_⟩
      obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 ψ.continuous ⟨h1.le, h2.le⟩
      exact ⟨t, ht⟩
  let U : Set Circle := Circle.exp '' Set.Ioo lo hi
  have hU : IsOpen U := isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  have hUc : IsClosed (c' '' Uᶜ) := (hU.isClosed_compl.isCompact.image c'.continuous).isClosed
  refine ⟨(c' '' Uᶜ)ᶜ, hUc.isOpen_compl, ?_, ?_⟩
  · rw [← hεe s]
    rintro ⟨u, hu, hue⟩
    have h1 : u = ε s := hemb.injective hue
    rw [h1] at hu
    apply hu
    rw [hψe s]
    exact ⟨ψ s, hmid s hs0 hs1, rfl⟩
  · rintro z ⟨hzZ, hzN⟩
    rw [← hrange] at hzZ
    obtain ⟨u, rfl⟩ := hzZ
    have hu : u ∈ U := by
      by_contra h
      exact hzN ⟨u, h, rfl⟩
    obtain ⟨θ, hθ, rfl⟩ := hu
    obtain ⟨t, ht⟩ := hivt θ hθ.1 hθ.2
    exact ⟨t, by rw [← hεe t, hψe t, ht]⟩

theorem local_arc_nbhd (b : Arc) {e : C(unitInterval, Space)} (he : Function.Injective e)
    (hsub : Set.range e ⊆ b.1) {s : unitInterval} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ N : Set Space, IsOpen N ∧ e s ∈ N ∧ b.1 ∩ N ⊆ Set.range e := by
  have hb : Nonempty (SegmentWitness b.1) ∨ Nonempty (CircleWitness b.1) := b.2
  rcases hb with h | h
  · exact local_arc_nbhd_segment h.some he hsub hs0 hs1
  · exact local_arc_nbhd_loop h.some he hsub hs0 hs1

end Topo.PLBigonSurgery
