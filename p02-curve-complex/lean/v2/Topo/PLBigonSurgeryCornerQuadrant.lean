import Topo.PLBigonSurgeryTwoArcs

/-!
# Open quadrants of a corner disk are all inside or all outside the bigon disk

First local step toward the corner structure of an empty bigon: an open quadrant of a
corner disk (in which `a` and `b` are the axes) cannot meet the frontier of `W.carrier`,
because that frontier lies in `a ∪ b`; by preconnectedness it is therefore either entirely
inside or entirely outside the closed bigon disk.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem frontier_carrier_subset {a b : Arc} (W : EmptyBigon a b) :
    frontier W.carrier ⊆ a.1 ∪ b.1 := by
  intro x hx
  rw [W.boundary] at hx
  rcases hx with hl | hr
  · exact Or.inl (W.left_on hl)
  · exact Or.inr (W.right_on hr)

/-- The open quadrant of the unit disk containing `z` (same signs of real and imaginary
parts), as a subset of the disk. -/
def quadrantOf (z : GenusTwo.Disk) : Set GenusTwo.Disk :=
  {w | ‖w.1‖ < 1 ∧ 0 < w.1.re * z.1.re ∧ 0 < w.1.im * z.1.im}

theorem quadrantOf_preconnected (z : GenusTwo.Disk) : IsPreconnected (quadrantOf z) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' quadrantOf z = Metric.ball (0 : ℂ) 1 ∩
      ({w : ℂ | 0 < w.re * z.1.re} ∩ {w : ℂ | 0 < w.im * z.1.im}) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mem_ball_zero_iff.mpr hu.1, hu.2.1, hu.2.2⟩
    · rintro ⟨hw, h1, h2⟩
      exact ⟨⟨w, Metric.ball_subset_closedBall hw⟩,
        ⟨mem_ball_zero_iff.mp hw, h1, h2⟩, rfl⟩
  rw [he]
  have hc1 : Convex ℝ {w : ℂ | 0 < w.re * z.1.re} := by
    rcases lt_trichotomy z.1.re 0 with h | h | h
    · have : {w : ℂ | 0 < w.re * z.1.re} = {w : ℂ | w.re < 0} := by
        ext w
        show 0 < w.re * z.1.re ↔ w.re < 0
        constructor
        · intro hw; nlinarith
        · intro hw; nlinarith
      rw [this]; exact convex_halfSpace_re_lt 0
    · have : {w : ℂ | 0 < w.re * z.1.re} = ∅ := by
        ext w; simp [h]
      rw [this]; exact convex_empty
    · have : {w : ℂ | 0 < w.re * z.1.re} = {w : ℂ | 0 < w.re} := by
        ext w
        show 0 < w.re * z.1.re ↔ 0 < w.re
        constructor
        · intro hw; nlinarith
        · intro hw; nlinarith
      rw [this]; exact convex_halfSpace_re_gt 0
  have hc2 : Convex ℝ {w : ℂ | 0 < w.im * z.1.im} := by
    rcases lt_trichotomy z.1.im 0 with h | h | h
    · have : {w : ℂ | 0 < w.im * z.1.im} = {w : ℂ | w.im < 0} := by
        ext w
        show 0 < w.im * z.1.im ↔ w.im < 0
        constructor
        · intro hw; nlinarith
        · intro hw; nlinarith
      rw [this]; exact convex_halfSpace_im_lt 0
    · have : {w : ℂ | 0 < w.im * z.1.im} = ∅ := by
        ext w; simp [h]
      rw [this]; exact convex_empty
    · have : {w : ℂ | 0 < w.im * z.1.im} = {w : ℂ | 0 < w.im} := by
        ext w
        show 0 < w.im * z.1.im ↔ 0 < w.im
        constructor
        · intro hw; nlinarith
        · intro hw; nlinarith
      rw [this]; exact convex_halfSpace_im_gt 0
  exact ((convex_ball (0 : ℂ) 1).inter (hc1.inter hc2)).isPreconnected

/-- Inside a corner disk, two points of the same open quadrant lie simultaneously in the
closed bigon disk or simultaneously outside it. -/
theorem corner_quadrant_constant {a b : Arc} (W : EmptyBigon a b)
    {F : C(GenusTwo.Disk, Space)}
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    {z w : GenusTwo.Disk} (hz : ‖z.1‖ < 1) (hzre : z.1.re ≠ 0) (hzim : z.1.im ≠ 0)
    (hw : w ∈ quadrantOf z) :
    F w ∈ W.carrier ↔ F z ∈ W.carrier := by
  have hzq : z ∈ quadrantOf z := ⟨hz, mul_self_pos.mpr hzre, mul_self_pos.mpr hzim⟩
  have hS : IsPreconnected (F '' quadrantOf z) :=
    (quadrantOf_preconnected z).image F F.continuous.continuousOn
  have hno : ∀ y, y ∈ F '' quadrantOf z → y ∉ frontier W.carrier := by
    rintro y ⟨u, hu, rfl⟩ hy
    rcases frontier_carrier_subset W hy with ha | hb
    · have h0 := (hFa u).mp ha
      have h1 := hu.2.2
      rw [h0, zero_mul] at h1
      exact lt_irrefl _ h1
    · have h0 := (hFb u).mp hb
      have h1 := hu.2.1
      rw [h0, zero_mul] at h1
      exact lt_irrefl _ h1
  have hzS : F z ∈ F '' quadrantOf z := ⟨z, hzq, rfl⟩
  have hwS : F w ∈ F '' quadrantOf z := ⟨w, hw, rfl⟩
  have hdis : Disjoint (interior W.carrier) W.carrierᶜ :=
    Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
  have hcover : F '' quadrantOf z ⊆ interior W.carrier ∪ W.carrierᶜ := by
    intro y hy
    by_cases hyW : y ∈ W.carrier
    · left
      by_contra hn
      exact hno y hy (by rw [W.patch.closed.frontier_eq]; exact ⟨hyW, hn⟩)
    · exact Or.inr hyW
  rcases hS.subset_or_subset isOpen_interior W.patch.closed.isOpen_compl hdis hcover with h | h
  · exact ⟨fun _ ↦ interior_subset (h hzS), fun _ ↦ interior_subset (h hwS)⟩
  · exact ⟨fun hFw ↦ absurd hFw (h hwS), fun hFz ↦ absurd hFz (h hzS)⟩

/-- Some open quadrant of a corner disk at a boundary point of the bigon disk lies in its
interior: the disk chart is open (Jordan--Schoenflies) and the bigon disk is the closure of
its interior. -/
theorem corner_quadrant_exists (hJ : JordanSchoenflies) {a b : Arc} (W : EmptyBigon a b)
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (hF0 : F ⟨0, by simp⟩ ∈ frontier W.carrier) :
    ∃ w : GenusTwo.Disk, ‖w.1‖ < 1 ∧ w.1.re ≠ 0 ∧ w.1.im ≠ 0 ∧
      F w ∈ interior W.carrier := by
  have hopen := GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F hFi
  have h0 : F ⟨0, by simp⟩ ∈ F '' SurfaceCurves.diskInterior :=
    ⟨⟨0, by simp⟩, by
      change ‖(0 : ℂ)‖ < 1
      simp, rfl⟩
  have hcl : F ⟨0, by simp⟩ ∈ closure (interior W.carrier) := by
    rw [diskPatch_regular W.patch]
    exact W.patch.closed.frontier_subset hF0
  obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.mp hcl _ hopen h0
  obtain ⟨w, hw, rfl⟩ := hyO
  refine ⟨w, hw, ?_, ?_, hyI⟩
  · intro hre
    exact Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inr ((hFb w).mpr hre)))
  · intro him
    exact Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inl ((hFa w).mpr him)))

end Topo.PLBigonSurgery
