import Topo.PLBigonSurgerySpectatorDistanceControl

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

def coordinateObstacle {D : Set Space} (q : DiskArc.Patch.Coordinates D)
    (B : Set Space) : Set ℂ := Subtype.val '' (q.map ⁻¹' B) ∪ {0}

theorem coordinateObstacle_closed {D B : Set Space} (q : DiskArc.Patch.Coordinates D)
    (hB : IsClosed B) : IsClosed (coordinateObstacle q B) :=
  ((hB.preimage q.map.continuous).isCompact.image continuous_subtype_val).isClosed.union
    isClosed_singleton

theorem coordinateObstacle_nonempty {D B : Set Space} (q : DiskArc.Patch.Coordinates D) :
    (coordinateObstacle q B).Nonempty := ⟨0, Or.inr rfl⟩

theorem coordinateObstacle_mem {D B : Set Space} (q : DiskArc.Patch.Coordinates D)
    (u : GenusTwo.Disk) (hu : q.map u ∈ B) : u.1 ∈ coordinateObstacle q B :=
  Or.inl ⟨u, hu, rfl⟩

theorem coordinateObstacle_not_mem {D B : Set Space} (q : DiskArc.Patch.Coordinates D)
    (u : GenusTwo.Disk) (hu : ‖u.1‖ = 1) (hx : q.map u ∉ B) :
    u.1 ∉ coordinateObstacle q B := by
  rintro (⟨v, hv, he⟩ | he)
  · exact hx (Subtype.ext he ▸ hv)
  · rw [he, norm_zero] at hu
    norm_num at hu

def shrinkBudget (A B C U T Θ : Set ℂ) (u0 u1 u : ℂ) : ℝ :=
  min (1 / 4) (min (Metric.infDist u A / 2)
    (min (Metric.infDist u B / 2) (min (Metric.infDist u U / 2)
      (min ((Metric.infDist u C + Metric.infDist u Θ) / 2)
        (min ((Metric.infDist u T + Metric.infDist u Θ) / 2)
          (min ‖u - u0‖ ‖u - u1‖))))))

theorem shrinkBudget_continuous (A B C U T Θ : Set ℂ) (u0 u1 : ℂ) :
    Continuous (shrinkBudget A B C U T Θ u0 u1) := by
  unfold shrinkBudget
  have hA := Metric.continuous_infDist_pt A
  have hB := Metric.continuous_infDist_pt B
  have hC := Metric.continuous_infDist_pt C
  have hU := Metric.continuous_infDist_pt U
  have hT := Metric.continuous_infDist_pt T
  have hΘ := Metric.continuous_infDist_pt Θ
  fun_prop

theorem shrinkBudget_bounds (A B C U T Θ : Set ℂ) (u0 u1 u : ℂ) :
    0 ≤ shrinkBudget A B C U T Θ u0 u1 u ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ 1 / 4 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ Metric.infDist u A / 2 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ Metric.infDist u B / 2 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ Metric.infDist u U / 2 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ (Metric.infDist u C + Metric.infDist u Θ) / 2 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ (Metric.infDist u T + Metric.infDist u Θ) / 2 ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ ‖u - u0‖ ∧
      shrinkBudget A B C U T Θ u0 u1 u ≤ ‖u - u1‖ := by
  refine ⟨?_, ?_⟩
  · unfold shrinkBudget
    have hA : 0 ≤ Metric.infDist u A := Metric.infDist_nonneg
    have hB : 0 ≤ Metric.infDist u B := Metric.infDist_nonneg
    have hC : 0 ≤ Metric.infDist u C := Metric.infDist_nonneg
    have hU : 0 ≤ Metric.infDist u U := Metric.infDist_nonneg
    have hT : 0 ≤ Metric.infDist u T := Metric.infDist_nonneg
    have hΘ : 0 ≤ Metric.infDist u Θ := Metric.infDist_nonneg
    positivity
  · have h : shrinkBudget A B C U T Θ u0 u1 u ≤
        min (1 / 4) (min (Metric.infDist u A / 2)
          (min (Metric.infDist u B / 2) (min (Metric.infDist u U / 2)
            (min ((Metric.infDist u C + Metric.infDist u Θ) / 2)
              (min ((Metric.infDist u T + Metric.infDist u Θ) / 2)
                (min ‖u - u0‖ ‖u - u1‖)))))) := le_rfl
    simpa only [le_min_iff, and_assoc] using h

theorem shrinkBudget_pos {A B C U T Θ : Set ℂ} {u0 u1 u : ℂ}
    (hA : 0 < Metric.infDist u A) (hB : 0 < Metric.infDist u B)
    (hU : 0 < Metric.infDist u U) (hC : 0 < Metric.infDist u C + Metric.infDist u Θ)
    (hT : 0 < Metric.infDist u T + Metric.infDist u Θ) (h0 : u ≠ u0) (h1 : u ≠ u1) :
    0 < shrinkBudget A B C U T Θ u0 u1 u := by
  unfold shrinkBudget
  simp only [lt_min_iff]
  exact ⟨by norm_num, by positivity, by positivity, by positivity,
    by positivity, by positivity, norm_pos_iff.mpr (sub_ne_zero.mpr h0),
    norm_pos_iff.mpr (sub_ne_zero.mpr h1)⟩

theorem shrinkBudget_zero_left (A B C U T Θ : Set ℂ) (u0 u1 : ℂ) :
    shrinkBudget A B C U T Θ u0 u1 u0 = 0 := by
  have h := shrinkBudget_bounds A B C U T Θ u0 u1 u0
  apply le_antisymm ?_ h.1
  simpa only [sub_self, norm_zero] using h.2.2.2.2.2.2.2.1

theorem shrinkBudget_zero_right (A B C U T Θ : Set ℂ) (u0 u1 : ℂ) :
    shrinkBudget A B C U T Θ u0 u1 u1 = 0 := by
  have h := shrinkBudget_bounds A B C U T Θ u0 u1 u1
  apply le_antisymm ?_ h.1
  simpa only [sub_self, norm_zero] using h.2.2.2.2.2.2.2.2

end Topo.PLBigonSurgery.G2
