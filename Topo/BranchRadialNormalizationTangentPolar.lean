import Topo.BranchRadialNormalizationIsolation

/-! For equal initial directions, the finite-intersection hypothesis and
continuity supply the small disk, angular bound, and side ordering. The only
remaining geometric datum is an actual polar representation in an open chart. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization

theorem normalize_tangent_polar_pair {j : ℂ → MarkedSphere.Space}
    (hj : IsOpenEmbedding j) {R : ℝ} (hR : 0 < R)
    (a b : Set MarkedSphere.Space) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (heq : f 0 = g 0)
    (ha : a ∩ carrier j R = j '' graph f R)
    (hb : b ∩ carrier j R = j '' graph g R)
    (hfinite : (a ∩ b).Finite) (h0 : j 0 ∈ a ∩ b) :
    ∃ S : ℝ, 0 < S ∧ S ≤ R ∧ ∃ H K : AmbientIsotopy MarkedSphere.marks,
      (∀ t x, x ∉ carrier j S → H.slice t x = x ∧ K.slice t x = x) ∧
      (∀ t, H.slice t '' a ∩ K.slice t '' b = a ∩ b) ∧
      AmbientIsotopic MarkedSphere.marks a (H.slice 1 '' a) ∧
      AmbientIsotopic MarkedSphere.marks b (K.slice 1 '' b) ∧
      (((H.slice 1 '' a) ∩ carrier j (S / 3) = j '' graph (fun _ ↦ Real.pi) (S / 3) ∧
        (K.slice 1 '' b) ∩ carrier j (S / 3) = j '' graph (fun _ ↦ 0) (S / 3)) ∨
       ((H.slice 1 '' a) ∩ carrier j (S / 3) = j '' graph (fun _ ↦ 0) (S / 3) ∧
        (K.slice 1 '' b) ∩ carrier j (S / 3) = j '' graph (fun _ ↦ Real.pi) (S / 3))) := by
  obtain ⟨T, hT, hiT, hmT⟩ := finite_intersection_disk hj hfinite h0
  let V := (fun r ↦ f r - g r) ⁻¹' Ioo (-Real.pi) Real.pi
  have hV : IsOpen V := isOpen_Ioo.preimage (hf.sub hg)
  have hV0 : (0 : ℝ) ∈ V := by
    change -Real.pi < f 0 - g 0 ∧ f 0 - g 0 < Real.pi
    rw [heq, sub_self]
    constructor <;> linarith [Real.pi_pos]
  obtain ⟨ε, hε, hbε⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hV0)
  let S := min R (min T (ε / 2))
  have hS : 0 < S := lt_min hR (lt_min hT (by linarith))
  have hSR : S ≤ R := min_le_left _ _
  have hST : S ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hSE : S ≤ ε / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hmarks : ∀ z, ‖z‖ ≤ S → j z ∈ MarkedSphere.marks → z = 0 :=
    fun z hz hm ↦ hmT z (hz.trans hST) hm
  have hbound : ∀ r ∈ Icc 0 S, -Real.pi < f r - g r ∧ f r - g r < Real.pi := by
    intro r hr
    exact hbε (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
      exact lt_of_le_of_lt (hr.2.trans hSE) (by linarith))
  have has := representation_restrict hj ha hSR
  have hbs := representation_restrict hj hb hSR
  have hiS : (a ∩ b) ∩ carrier j S = {j 0} := by
    ext x
    constructor
    · intro hx
      have hxt : x ∈ (a ∩ b) ∩ carrier j T := ⟨hx.1, carrier_mono j hST hx.2⟩
      rwa [hiT] at hxt
    · rintro rfl
      exact ⟨h0, ⟨⟨0, by simpa only [Metric.mem_closedBall, dist_zero_right, norm_zero]
        using hS.le⟩, rfl⟩⟩
  have hji : j '' (graph f S ∩ graph g S) = {j 0} := by
    rw [Set.image_inter hj.injective, ← has, ← hbs]
    calc
      _ = (a ∩ b) ∩ carrier j S := by ext x; simp only [mem_inter_iff]; tauto
      _ = {j 0} := hiS
  have hgraph : graph f S ∩ graph g S = {0} := by
    ext z
    constructor
    · intro hz
      have hzj : j z ∈ ({j 0} : Set MarkedSphere.Space) := hji ▸ ⟨z, hz, rfl⟩
      exact hj.injective hzj
    · rintro rfl
      exact ⟨center_mem_graph f hS.le, center_mem_graph g hS.le⟩
  rcases disjoint_graphs_gap_order hf hg hgraph with hpos | hneg
  · have hgap : ∀ r, 0 < r → r ≤ S → 0 < f r - g r ∧ f r - g r < 2 * Real.pi := by
      intro r hr0 hrS
      exact ⟨hpos r ⟨hr0, hrS⟩, lt_trans (hbound r ⟨hr0.le, hrS⟩).2
        (by linarith [Real.pi_pos])⟩
    obtain ⟨H, K, hs, hi, hna, hnb, hca, hcb⟩ :=
      normalize_in_chart hj hS MarkedSphere.marks a b hmarks f g hf hg has hbs hgap
    exact ⟨S, hS, hSR, H, K, hs, hi, hca, hcb, Or.inl ⟨hna, hnb⟩⟩
  · have hgap : ∀ r, 0 < r → r ≤ S → 0 < g r - f r ∧ g r - f r < 2 * Real.pi := by
      intro r hr0 hrS
      have hh := (hbound r ⟨hr0.le, hrS⟩).1
      exact ⟨hneg r ⟨hr0, hrS⟩, by linarith [Real.pi_pos]⟩
    obtain ⟨K, H, hs, hi, hnb, hna, hcb, hca⟩ :=
      normalize_in_chart hj hS MarkedSphere.marks b a hmarks g f hg hf hbs has hgap
    refine ⟨S, hS, hSR, H, K, ?_, ?_, hca, hcb, Or.inr ⟨hna, hnb⟩⟩
    · intro t x hx; exact (hs t x hx).symm
    · intro t
      simpa only [Set.inter_comm] using hi t

end Topo.BranchRadialNormalization
