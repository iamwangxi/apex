import Topo.OctagonComplexManifold
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.RingTheory.Complex

/-! Positive real Jacobian determinants for the certified complex atlas. -/
noncomputable section
open Set Topology Filter
open scoped Manifold ContDiff

namespace Topo.GenusTwo.AnalyticTransitions
open HolomorphicCoordinates

theorem analytic_partial_deriv_ne_zero (g : OpenPartialHomeomorph ℂ ℂ)
    (hg : g ∈ contDiffGroupoid ω 𝓘(ℂ)) {w : ℂ} (hw : w ∈ g.source) :
    deriv g w ≠ 0 := by
  have hf : ContDiffOn ℂ ω g g.source := by
    simpa [contDiffPregroupoid, Function.comp_def] using hg.1
  have hi : ContDiffOn ℂ ω g.symm g.target := by
    simpa [contDiffPregroupoid, Function.comp_def] using hg.2
  have hd := (hf.differentiableOn (by simp)).differentiableAt (g.open_source.mem_nhds hw)
  have hdi := (hi.differentiableOn (by simp)).differentiableAt
    (g.open_target.mem_nhds (g.map_source hw))
  have hleft : (fun z ↦ g.symm (g z)) =ᶠ[𝓝 w] id := g.eventually_left_inverse hw
  have he : id =ᶠ[𝓝 w] (fun z ↦ g.symm (g z)) := hleft.symm
  have hcomp := (hdi.hasDerivAt.comp w hd.hasDerivAt).congr_of_eventuallyEq he
  have hprod : deriv g.symm (g w) * deriv g w = 1 := by
    simpa using hcomp.deriv.symm
  intro hz
  simp [hz] at hprod

theorem complex_scalar_real_det (z : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ z).restrictScalars ℝ).det = Complex.normSq z := by
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    ContinuousLinearMap.det_toSpanSingleton]

/-- Every atlas transition preserves the standard real orientation. -/
theorem conformalAtlas_transition_real_det_pos (e f : OpenPartialHomeomorph Space ℂ)
    (he : e ∈ conformalAtlas) (hf : f ∈ conformalAtlas)
    {w : ℂ} (hw : w ∈ (e.symm.trans f).source) :
    0 < (fderiv ℝ (e.symm.trans f) w).det := by
  let g := e.symm.trans f
  have hG := conformalAtlas_compatible e f he hf
  have hd := (conformalAtlas_transition_differentiableOn e f he hf).differentiableAt
    (g.open_source.mem_nhds hw)
  have hreal := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [hreal.fderiv, complex_scalar_real_det, Complex.normSq_eq_norm_sq]
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (analytic_partial_deriv_ne_zero g hG hw))

end Topo.GenusTwo.AnalyticTransitions
