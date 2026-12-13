import Topo.SubsurfaceCurveGeometry
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Pulling a topological normal crossing back along an embedding that is open on an open
subset.  The chart domain is first shrunk to a small square, which is homeomorphic to the
plane by a map preserving both coordinate axes. -/
noncomputable section
open Set Topology Metric

namespace Topo.CappedTorusBridge
open SurfaceCurves

/-- The open unit square is homeomorphic to the plane preserving the axes. -/
theorem exists_axes_homeo :
    ∃ Φ : ball (0 : ℝ × ℝ) 1 ≃ₜ ℝ × ℝ,
      (∀ q, (Φ q).1 = 0 ↔ (q : ℝ × ℝ).1 = 0) ∧ (∀ q, (Φ q).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      Φ ⟨0, mem_ball_self one_pos⟩ = 0 := by
  have hq (q : ball (0 : ℝ × ℝ) 1) : (Homeomorph.unitBall (E := ℝ × ℝ)).symm q =
      (√(1 - ‖(q : ℝ × ℝ)‖ ^ 2))⁻¹ • (q : ℝ × ℝ) := by
    rw [Homeomorph.unitBall_symm_apply]
    exact OpenPartialHomeomorph.univUnitBall_symm_apply (q : ℝ × ℝ)
  have hne (q : ball (0 : ℝ × ℝ) 1) : (√(1 - ‖(q : ℝ × ℝ)‖ ^ 2))⁻¹ ≠ 0 := by
    have h : ‖(q : ℝ × ℝ)‖ < 1 := mem_ball_zero_iff.mp q.2
    have : 0 < 1 - ‖(q : ℝ × ℝ)‖ ^ 2 := by nlinarith [norm_nonneg (q : ℝ × ℝ)]
    exact inv_ne_zero (Real.sqrt_pos.mpr this).ne'
  refine ⟨(Homeomorph.unitBall (E := ℝ × ℝ)).symm, ?_, ?_, ?_⟩
  · intro q
    rw [hq]
    simp [hne q]
  · intro q
    rw [hq]
    simp [hne q]
  · rw [hq]
    simp

/-- A normal-crossing chart can be shrunk into any open neighbourhood. -/
theorem crossesAt_shrink {X : Type*} [TopologicalSpace X] {A B : Set X} {x : X}
    (h : CrossesAt A B x) {N : Set X} (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ U : Set X, IsOpen U ∧ U ⊆ N ∧ ∃ hx : x ∈ U, ∃ e : U ≃ₜ (ℝ × ℝ),
      e ⟨x, hx⟩ = (0, 0) ∧ (∀ y : U, y.1 ∈ A ↔ (e y).2 = 0) ∧
      (∀ y : U, y.1 ∈ B ↔ (e y).1 = 0) := by
  obtain ⟨U, hU, hxU, k, hk0, hA, hB⟩ := h
  let G : Set (ℝ × ℝ) := k '' {y : U | y.1 ∈ N}
  have hG : IsOpen G := k.isOpenMap _ (hN.preimage continuous_subtype_val)
  have h0G : ((0 : ℝ), (0 : ℝ)) ∈ G := ⟨⟨x, hxU⟩, hxN, hk0⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hG _ h0G
  let s : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.smulOfNeZero δ⁻¹ (inv_ne_zero hδ.ne')
  let k' : U ≃ₜ ℝ × ℝ := k.trans s
  have hk' (y : U) : k' y = δ⁻¹ • k y := rfl
  obtain ⟨Φ, hΦ1, hΦ2, hΦ0⟩ := exists_axes_homeo
  let Y' : Set U := {y | k' y ∈ ball (0 : ℝ × ℝ) 1}
  have hY' : IsOpen Y' := isOpen_ball.preimage k'.continuous
  let V : Set X := Subtype.val '' Y'
  have hV : IsOpen V := hU.isOpenMap_subtype_val _ hY'
  let j : Y' ≃ₜ V := IsEmbedding.subtypeVal.homeomorphImage Y'
  let m : Y' ≃ₜ ball (0 : ℝ × ℝ) 1 := k'.subtype (fun y ↦ Iff.rfl)
  let l : V ≃ₜ ℝ × ℝ := j.symm.trans (m.trans Φ)
  have hx0 : k' ⟨x, hxU⟩ = 0 := by
    rw [hk', hk0]; simp
  have hxY : (⟨x, hxU⟩ : U) ∈ Y' := by
    change k' ⟨x, hxU⟩ ∈ ball (0 : ℝ × ℝ) 1
    rw [hx0]; exact mem_ball_self one_pos
  have hxV : x ∈ V := ⟨⟨x, hxU⟩, hxY, rfl⟩
  have hVN : V ⊆ N := by
    rintro _ ⟨y, hy, rfl⟩
    have h1 : k y ∈ ball (0 : ℝ × ℝ) δ := by
      have h2 : ‖δ⁻¹ • k y‖ < 1 := by
        have := hy
        change k' y ∈ ball (0 : ℝ × ℝ) 1 at this
        simpa [hk'] using this
      rw [mem_ball_zero_iff]
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hδ] at h2
      have := mul_lt_mul_of_pos_left h2 hδ
      rw [← mul_assoc, mul_inv_cancel₀ hδ.ne'] at this
      linarith
    obtain ⟨y₂, hy₂, hky₂⟩ := hball h1
    have : y₂ = y := k.injective hky₂
    rw [← this]; exact hy₂
  -- key computation of the chart
  have hl (z : V) : ∃ y : Y', j y = z ∧ l z = Φ ⟨k' y.1, y.2⟩ := by
    obtain ⟨y, rfl⟩ := j.surjective z
    refine ⟨y, rfl, ?_⟩
    change Φ (m (j.symm (j y))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  refine ⟨V, hV, hVN, hxV, l, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hlz⟩ := hl ⟨x, hxV⟩
    have hyx : y.1 = ⟨x, hxU⟩ := by
      have h' : ((j y : V) : X) = x := congrArg Subtype.val hy
      have h'' : y.1.1 = x := h'
      exact Subtype.ext h''
    rw [hlz]
    have : (⟨k' y.1, y.2⟩ : ball (0 : ℝ × ℝ) 1) = ⟨0, mem_ball_self one_pos⟩ := by
      apply Subtype.ext
      change k' y.1 = 0
      rw [hyx, hx0]
    rw [this, hΦ0]; rfl
  · intro z
    obtain ⟨y, hy, hlz⟩ := hl z
    have hz : z.1 = y.1.1 := by rw [← hy]; rfl
    rw [hlz, hΦ2, hz]
    change y.1.1 ∈ A ↔ (k' y.1).2 = 0
    rw [hk', hA y.1]
    simp [hδ.ne']
  · intro z
    obtain ⟨y, hy, hlz⟩ := hl z
    have hz : z.1 = y.1.1 := by rw [← hy]; rfl
    rw [hlz, hΦ1, hz]
    change y.1.1 ∈ B ↔ (k' y.1).1 = 0
    rw [hk', hB y.1]
    simp [hδ.ne']

/-- Pull a normal crossing back along an embedding that is open on an open set. -/
theorem crossesAt_of_image_open {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : IsEmbedding e) {V : Set Y} (hV : IsOpen V) (hVo : IsOpen (e '' V))
    {A B : Set Y} {x : Y} (hxV : x ∈ V) (h : CrossesAt (e '' A) (e '' B) (e x)) :
    CrossesAt A B x := by
  obtain ⟨U, hU, hUN, hxU, k, hk0, hA, hB⟩ := crossesAt_shrink h hVo ⟨x, hxV, rfl⟩
  let V' : Set Y := e ⁻¹' U ∩ V
  have hV' : IsOpen V' := (hU.preimage he.continuous).inter hV
  let r : V' → U := fun y ↦ ⟨e y.1, y.2.1⟩
  have hr : IsEmbedding r := by
    refine IsEmbedding.of_comp (f := r) (g := (Subtype.val : U → X)) ?_
      continuous_subtype_val ?_
    · exact (he.continuous.comp continuous_subtype_val).subtype_mk _
    · exact he.comp IsEmbedding.subtypeVal
  have hs : Function.Surjective r := by
    intro u
    obtain ⟨y, hyV, hy⟩ := hUN u.2
    exact ⟨⟨y, by rw [Set.mem_preimage, hy]; exact u.2, hyV⟩, Subtype.ext hy⟩
  let r' : V' ≃ₜ U := hr.toHomeomorphOfSurjective hs
  have hr' (y : V') : r' y = ⟨e y.1, y.2.1⟩ := rfl
  have hxV' : x ∈ V' := ⟨by rw [Set.mem_preimage]; exact hxU, hxV⟩
  refine ⟨V', hV', hxV', r'.trans k, ?_, ?_, ?_⟩
  · change k (r' ⟨x, hxV'⟩) = (0, 0)
    rw [hr']
    exact hk0
  · intro y
    change y.1 ∈ A ↔ (k (r' y)).2 = 0
    rw [hr', ← hA, he.injective.mem_set_image]
  · intro y
    change y.1 ∈ B ↔ (k (r' y)).1 = 0
    rw [hr', ← hB, he.injective.mem_set_image]

theorem transverse_of_image {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {e : Y → X} (he : IsEmbedding e) {V : Set Y} (hV : IsOpen V) (hVo : IsOpen (e '' V))
    {A B : Set Y} (hAB : A ∩ B ⊆ V) (h : Transverse (e '' A) (e '' B)) :
    Transverse A B := by
  refine ⟨?_, fun x hx ↦ crossesAt_of_image_open he hV hVo (hAB hx) ?_⟩
  · have h1 : (e '' A ∩ e '' B).Finite := h.1
    rw [← Set.image_inter he.injective] at h1
    exact Set.Finite.of_finite_image h1 he.injective.injOn
  · exact h.2 (e x) ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩

end Topo.CappedTorusBridge
