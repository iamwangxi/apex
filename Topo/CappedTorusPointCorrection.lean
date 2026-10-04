import Topo.GenusTwoClassicalInputs
import Mathlib.Topology.Algebra.Group.Basic

/-! Point correction on a topological abelian group, in particular on the
closed standard torus.  This proves the motion-level injectivity of forgetting
one marked point by translations; it is not a disk-relative isotopy theorem. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusModel

abbrev StandardTorus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

namespace PointCorrection
universe u
variable {X : Type u} [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]

def corrected (H : SurfaceCurves.Motion X) (p : X) : SurfaceCurves.Motion X where
  slice t := (H.slice t).trans (Homeomorph.addLeft (p - H.slice t p))
  continuous := by
    change Continuous (fun q : X × unitInterval ↦ p - H.slice q.2 p + H.slice q.2 q.1)
    exact (continuous_const.sub
      (H.continuous.comp (continuous_const.prodMk continuous_snd))).add H.continuous
  inverse_continuous := by
    change Continuous (fun q : X × unitInterval ↦
      (H.slice q.2).symm (-(p - H.slice q.2 p) + q.1))
    exact H.inverse_continuous.comp
      (((continuous_const.sub
        (H.continuous.comp (continuous_const.prodMk continuous_snd))).neg.add
          continuous_fst).prodMk continuous_snd)
  at_zero x := by
    change p - H.slice 0 p + H.slice 0 x = x
    rw [H.at_zero, H.at_zero, sub_self, zero_add]

@[simp] theorem corrected_apply (H : SurfaceCurves.Motion X) (p : X)
    (t : unitInterval) (x : X) :
    (corrected H p).slice t x = p - H.slice t p + H.slice t x := rfl

@[simp] theorem corrected_fixes (H : SurfaceCurves.Motion X) (p : X)
    (t : unitInterval) : (corrected H p).slice t p = p := by
  rw [corrected_apply, sub_add_cancel]

theorem corrected_endpoint (H : SurfaceCurves.Motion X) (p : X)
    (h : H.slice 1 p = p) : (corrected H p).slice 1 = H.slice 1 := by
  ext x
  rw [corrected_apply, h, sub_self, zero_add]

/-- Every ambient motion whose endpoint fixes `p` has a replacement fixing
`p` throughout and having exactly the same endpoint homeomorphism. -/
theorem exists_point_fixed_motion (H : SurfaceCurves.Motion X) (p : X)
    (h : H.slice 1 p = p) :
    ∃ K : SurfaceCurves.Motion X, (∀ t, K.slice t p = p) ∧ K.slice 1 = H.slice 1 :=
  ⟨corrected H p, corrected_fixes H p, corrected_endpoint H p h⟩

end PointCorrection
end Topo.CappedTorusModel
