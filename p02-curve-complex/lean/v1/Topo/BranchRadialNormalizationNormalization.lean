import Topo.BranchRadialNormalizationChart

/-! Local-to-global normalization, exact preservation of all other intersection
points, and preservation of the original ambient-isotopy classes. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

theorem graph_restrict {f : ℝ → ℝ} {R S : ℝ} (hSR : S ≤ R) :
    graph f R ∩ Metric.closedBall 0 S = graph f S := by
  ext z
  constructor
  · rintro ⟨⟨r, hr, rfl⟩, hz⟩
    refine ⟨r, ⟨hr.1, ?_⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_polar,
      abs_of_nonneg hr.1] using hz
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, ⟨hr.1, hr.2.trans hSR⟩, rfl⟩, by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_polar,
        abs_of_nonneg hr.1] using hr.2⟩

theorem carrier_mono (j : ℂ → X) {S R : ℝ} (hSR : S ≤ R) :
    carrier j S ⊆ carrier j R := by
  rw [carrier_eq, carrier_eq]
  exact Set.image_mono (Metric.closedBall_subset_closedBall hSR)

theorem representation_restrict {j : ℂ → X} (hj : IsOpenEmbedding j)
    {a : Set X} {f : ℝ → ℝ} {R S : ℝ}
    (ha : a ∩ carrier j R = j '' graph f R) (hSR : S ≤ R) :
    a ∩ carrier j S = j '' graph f S := by
  calc
    a ∩ carrier j S = (a ∩ carrier j R) ∩ carrier j S := by
      ext x; constructor
      · intro hx; exact ⟨⟨hx.1, carrier_mono j hSR hx.2⟩, hx.2⟩
      · exact fun hx ↦ ⟨hx.1.1, hx.2⟩
    _ = (j '' graph f R) ∩ (j '' Metric.closedBall 0 S) := by rw [ha, carrier_eq]
    _ = j '' (graph f R ∩ Metric.closedBall 0 S) := (Set.image_inter hj.injective).symm
    _ = j '' graph f S := by rw [graph_restrict hSR]

theorem chartTwist_image_carrier {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    (hR : 0 < R) (B : Set X) (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (d : ℝ → ℝ) (hd : Continuous d) (hout : ∀ r, 2 * R / 3 ≤ r → d r = 0)
    (t : unitInterval) {S : ℝ} (hSR : S ≤ R) :
    (chartTwist hj hR B hB d hd hout).slice t '' carrier j S = carrier j S := by
  rw [carrier_eq]
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzn : ‖z‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    rw [chartTwist_inside hj hR B hB d hd hout t (hzn.trans hSR)]
    exact ⟨twist d t z, by simpa only [Metric.mem_closedBall, dist_zero_right,
      norm_twist] using hzn, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hzn : ‖z‖ ≤ S := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    refine ⟨j (twist d (-(t : ℝ)) z), ⟨twist d (-(t : ℝ)) z, ?_, rfl⟩, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right, norm_twist] using hzn
    · rw [chartTwist_inside hj hR B hB d hd hout t (by simpa using hzn.trans hSR)]
      rw [← twist_add]; simp

theorem chartTwist_image_graph {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    (hR : 0 < R) (B : Set X) (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (d : ℝ → ℝ) (hd : Continuous d) (hout : ∀ r, 2 * R / 3 ≤ r → d r = 0)
    (t : unitInterval) (f : ℝ → ℝ) {S : ℝ} (hSR : S ≤ R) :
    (chartTwist hj hR B hB d hd hout).slice t '' (j '' graph f S) =
      j '' graph (fun r ↦ f r + (t : ℝ) * d r) S := by
  rw [← twist_image_graph, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro z hz
  exact chartTwist_inside hj hR B hB d hd hout t ((graph_norm hz).trans hSR)

theorem outside_image_iff {D a : Set X} (h : X ≃ₜ X)
    (hf : ∀ x, x ∉ D → h x = x) {x : X} (hx : x ∉ D) :
    x ∈ h '' a ↔ x ∈ a := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hyx : y = x := h.injective (he.trans (hf x hx).symm)
    exact hyx ▸ hy
  · exact fun ha ↦ ⟨x, ha, hf x hx⟩

/-- The geometric hypotheses are explicit polar-coordinate representations,
not isotopies, standard-form outputs, or any numbered lemma of the paper.
Each arc has its own motion; a single common smooth motion would preserve a
shared tangent direction. The intersection set is unchanged at EVERY time. -/
theorem normalize_in_chart {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    (hR : 0 < R) (B a b : Set X)
    (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (ha : a ∩ carrier j R = j '' graph f R)
    (hb : b ∩ carrier j R = j '' graph g R)
    (hgap : ∀ r, 0 < r → r ≤ R → 0 < f r - g r ∧ f r - g r < 2 * Real.pi) :
    ∃ H K : AmbientIsotopy B,
      (∀ t x, x ∉ carrier j R → H.slice t x = x ∧ K.slice t x = x) ∧
      (∀ t, H.slice t '' a ∩ K.slice t '' b = a ∩ b) ∧
      (H.slice 1 '' a) ∩ carrier j (R / 3) = j '' graph (fun _ ↦ Real.pi) (R / 3) ∧
      (K.slice 1 '' b) ∩ carrier j (R / 3) = j '' graph (fun _ ↦ 0) (R / 3) ∧
      AmbientIsotopic B a (H.slice 1 '' a) ∧ AmbientIsotopic B b (K.slice 1 '' b) := by
  let d := fun r ↦ cutoff R r * (Real.pi - f r)
  let e := fun r ↦ cutoff R r * (0 - g r)
  have hd : Continuous d := (continuous_cutoff R).mul (continuous_const.sub hf)
  have he : Continuous e := (continuous_cutoff R).mul (continuous_const.sub hg)
  have hdo : ∀ r, 2 * R / 3 ≤ r → d r = 0 := fun r hr ↦ by
    simp [d, cutoff_outer hR hr]
  have heo : ∀ r, 2 * R / 3 ≤ r → e r = 0 := fun r hr ↦ by
    simp [e, cutoff_outer hR hr]
  let H := chartTwist hj hR B hB d hd hdo
  let K := chartTwist hj hR B hB e he heo
  have hHD : ∀ t, H.slice t '' carrier j R = carrier j R := fun t ↦
    chartTwist_image_carrier hj hR B hB d hd hdo t le_rfl
  have hKD : ∀ t, K.slice t '' carrier j R = carrier j R := fun t ↦
    chartTwist_image_carrier hj hR B hB e he heo t le_rfl
  have hHi : ∀ t, (H.slice t '' a) ∩ carrier j R =
      j '' graph (normalizeAngle R f Real.pi t) R := by
    intro t
    rw [← hHD t, ← Set.image_inter (H.slice t).injective, ha]
    exact chartTwist_image_graph hj hR B hB d hd hdo t f le_rfl
  have hKi : ∀ t, (K.slice t '' b) ∩ carrier j R =
      j '' graph (normalizeAngle R g 0 t) R := by
    intro t
    rw [← hKD t, ← Set.image_inter (K.slice t).injective, hb]
    exact chartTwist_image_graph hj hR B hB e he heo t g le_rfl
  have hlocal : ∀ t, ((H.slice t '' a) ∩ (K.slice t '' b)) ∩ carrier j R = {j 0} := by
    intro t
    calc
      _ = ((H.slice t '' a) ∩ carrier j R) ∩ ((K.slice t '' b) ∩ carrier j R) := by
        ext x; simp only [mem_inter_iff]; tauto
      _ = j '' (graph (normalizeAngle R f Real.pi t) R ∩
          graph (normalizeAngle R g 0 t) R) := by
        rw [hHi, hKi, Set.image_inter hj.injective]
      _ = {j 0} := by
        rw [graph_inter_eq_center hR.le (fun r hr0 hrR ↦ normalize_gap t (hgap r hr0 hrR))]
        simp
  have horiginal : (a ∩ b) ∩ carrier j R = {j 0} := by
    have h := hlocal 0
    simpa only [H.at_zero, K.at_zero, Set.image_id'] using h
  refine ⟨H, K, ?_, ?_, ?_, ?_, ⟨H, rfl⟩, ⟨K, rfl⟩⟩
  · intro t x hx
    exact ⟨chartTwist_outside hj hR B hB d hd hdo t hx,
      chartTwist_outside hj hR B hB e he heo t hx⟩
  · intro t
    ext x
    by_cases hx : x ∈ carrier j R
    · have ht : x ∈ H.slice t '' a ∩ K.slice t '' b ↔ x = j 0 := by
        simpa only [mem_inter_iff, hx, and_true, mem_singleton_iff] using
          Set.ext_iff.mp (hlocal t) x
      have h0 : x ∈ a ∩ b ↔ x = j 0 := by
        simpa only [mem_inter_iff, hx, and_true, mem_singleton_iff] using
          Set.ext_iff.mp horiginal x
      exact ht.trans h0.symm
    · simp only [mem_inter_iff, outside_image_iff (H.slice t)
        (fun y hy ↦ chartTwist_outside hj hR B hB d hd hdo t hy) hx,
        outside_image_iff (K.slice t)
        (fun y hy ↦ chartTwist_outside hj hR B hB e he heo t hy) hx]
  · have hSR : R / 3 ≤ R := by linarith
    rw [← chartTwist_image_carrier hj hR B hB d hd hdo 1 hSR,
      ← Set.image_inter (H.slice 1).injective, representation_restrict hj ha hSR,
      chartTwist_image_graph hj hR B hB d hd hdo 1 f hSR]
    apply congrArg (Set.image j)
    ext z
    constructor <;> rintro ⟨r, hr, rfl⟩
    · exact ⟨r, hr, congrArg (polar r) (normalize_inner hR hr.2 f Real.pi)⟩
    · exact ⟨r, hr, (congrArg (polar r) (normalize_inner hR hr.2 f Real.pi)).symm⟩
  · have hSR : R / 3 ≤ R := by linarith
    rw [← chartTwist_image_carrier hj hR B hB e he heo 1 hSR,
      ← Set.image_inter (K.slice 1).injective, representation_restrict hj hb hSR,
      chartTwist_image_graph hj hR B hB e he heo 1 g hSR]
    apply congrArg (Set.image j)
    ext z
    constructor <;> rintro ⟨r, hr, rfl⟩
    · exact ⟨r, hr, congrArg (polar r) (normalize_inner hR hr.2 g 0)⟩
    · exact ⟨r, hr, (congrArg (polar r) (normalize_inner hR hr.2 g 0)).symm⟩

end Topo.BranchRadialNormalization
