import Topo.PLBigonSurgeryRightCorner

/-!
# The R-side arc of `frontier E`

`rside_arc_core` builds an embedded interval in `frontier E` from `F_p(-pmR)` to `F_q(-pmR)`: the
outer arc of `K_p` from parameter `2/3` to `1`, then the part of `R = range W.right` between the two
corner ends, then the outer arc of `K_q`.  Every point of it lies in the tube `T` and has an open
neighbourhood `N` with `N ∩ b ⊆ E`.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem affI_symm (t0 t1 u : unitInterval) :
    affI t0 t1 u = affI t1 t0 (unitInterval.symm u) := by
  apply Subtype.ext
  rw [affI_val, affI_val, unitInterval.coe_symm_eq]
  ring

theorem affI_injective_of_ne {t0 t1 : unitInterval} (h : t0 ≠ t1) :
    Function.Injective (affI t0 t1) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · exact affI_injective h'
  · intro s s' hss
    rw [affI_symm t0 t1 s, affI_symm t0 t1 s'] at hss
    have h2 := affI_injective h' hss
    exact (unitInterval.symm_symm s).symm.trans ((congrArg unitInterval.symm h2).trans
      (unitInterval.symm_symm s'))

theorem outerArc_mem_closure {F : C(GenusTwo.Disk, Space)} {a b : Arc} {W : EmptyBigon a b}
    (hF : CornerChart W F) (τ : unitInterval) : outerArc F τ ∈ closure (F '' pacRegion) := by
  have hxfr : outerArc F τ ∈ frontier (closure (F '' pacRegion)) := by
    rw [hF.frontier_K]
    exact Or.inr ⟨τ, rfl⟩
  exact isClosed_closure.frontier_subset hxfr

theorem cornerArc_one_eq_outerArc_one (F : C(GenusTwo.Disk, Space)) :
    cornerArc F 1 = outerArc F 1 := by
  show F (cornerPt 1) = F (outerPt 1)
  congr 1
  apply Subtype.ext
  rw [cornerPt_val, outerPt_val, cornerC_one, outerC_one]

theorem outerArc_one_mem_right {a b : Arc} {W : EmptyBigon a b} {F : C(GenusTwo.Disk, Space)}
    (hF : CornerChart W F) : outerArc F 1 ∈ Set.range W.right := by
  rw [← imagSegArc_one]
  exact imagSegArc_mem_right hF 1

theorem outerArc_mem_range (F : C(GenusTwo.Disk, Space)) (τ : unitInterval) :
    outerArc F τ ∈ Set.range F := ⟨outerPt τ, rfl⟩

theorem twoThirds_lt_one : twoThirds < 1 := by
  show (2 / 3 : ℝ) < 1
  norm_num

theorem twoThirds_ne_one : (1 : unitInterval) ≠ twoThirds := twoThirds_lt_one.ne'

end Topo.PLBigonSurgery
