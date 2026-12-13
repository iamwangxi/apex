import Topo.BranchRadialNormalizationProper
import Topo.ClassicalInputExamples
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! An unconditional nonconstant ambient motion of the ACTUAL six-mark sphere,
supported in a small chart disk and fixing all six marks. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationSphereSanity
open MarkedSphere BranchRadialNormalization

def planeEquiv : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).trans
    ((Homeomorph.finTwoArrow).trans Complex.equivRealProdCLM.toHomeomorph.symm)

theorem planeEquiv_zero : planeEquiv 0 = 0 := by
  apply Complex.ext <;> rfl
theorem planeEquiv_symm_zero : planeEquiv.symm 0 = 0 := by
  apply planeEquiv.injective
  rw [Homeomorph.apply_symm_apply, planeEquiv_zero]

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨by simp⟩

def chart := stereographic' 2 (mark 3)

theorem mark_antipodes : -(mark 3) = mark 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [mark, markVector, PiLp.single_apply]

theorem chart_center : chart (mark 0) = 0 := by
  rw [← mark_antipodes]
  unfold chart stereographic'
  simp only [OpenPartialHomeomorph.trans_apply,
    Homeomorph.toOpenPartialHomeomorph_apply, stereographic_apply_neg]
  simp

def chartMap (z : ℂ) : Space := chart.symm (planeEquiv.symm z)

theorem chartMap_openEmbedding : IsOpenEmbedding chartMap := by
  have hq : IsOpenEmbedding chart.symm :=
    chart.symm.isOpenEmbedding (by simp [chart])
  exact hq.comp planeEquiv.symm.isOpenEmbedding

theorem chartMap_center : chartMap 0 = mark 0 := by
  rw [chartMap, planeEquiv_symm_zero, ← chart_center]
  apply chart.left_inv
  simp only [chart, stereographic'_source, mem_compl_iff, mem_singleton_iff]
  intro he
  exact (by decide : (0 : Mark) ≠ 3) (mark_injective he)

/-- This is a real sphere isotopy, not a conditional Cover witness and not
an empty or identity example. Directions near mark 0 turn by a half-turn. -/
theorem supported_sphere_motion :
    ∃ R : ℝ, 0 < R ∧ ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ carrier chartMap R → H.slice t x = x) ∧
      H.slice 1 (chartMap ((R / 6 : ℝ) : ℂ)) = chartMap (-((R / 6 : ℝ) : ℂ)) ∧
      H.slice 1 (chartMap ((R / 6 : ℝ) : ℂ)) ≠ chartMap ((R / 6 : ℝ) : ℂ) := by
  obtain ⟨R, hR, hm⟩ := chart_mark_free_radius chartMap_openEmbedding
  let d := fun r ↦ cutoff R r * Real.pi
  have hd : Continuous d := (continuous_cutoff R).mul continuous_const
  have ho : ∀ r, 2 * R / 3 ≤ r → d r = 0 := fun r hr ↦ by
    simp [d, cutoff_outer hR hr]
  let H := chartTwist chartMap_openEmbedding hR marks hm d hd ho
  have hz : ‖((R / 6 : ℝ) : ℂ)‖ ≤ R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hinner : ‖((R / 6 : ℝ) : ℂ)‖ ≤ R / 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have he : H.slice 1 (chartMap ((R / 6 : ℝ) : ℂ)) =
      chartMap (-((R / 6 : ℝ) : ℂ)) := by
    rw [chartTwist_inside chartMap_openEmbedding hR marks hm d hd ho 1 hz]
    rw [twist]
    have hdi : d ‖((R / 6 : ℝ) : ℂ)‖ = Real.pi := by
      rw [show d ‖((R / 6 : ℝ) : ℂ)‖ = cutoff R ‖((R / 6 : ℝ) : ℂ)‖ * Real.pi from rfl,
        cutoff_inner hR hinner, one_mul]
    rw [hdi]
    simp
  refine ⟨R, hR, H, ?_, he, ?_⟩
  · intro t x hx
    exact chartTwist_outside chartMap_openEmbedding hR marks hm d hd ho t hx
  · rw [he]
    intro h
    have hn := chartMap_openEmbedding.injective h
    have hr := congrArg Complex.re hn
    simp only [Complex.neg_re, Complex.ofReal_re] at hr
    linarith

theorem sphere_proper_sanity :
    ∃ H : AmbientIsotopy marks,
      GenusTwoSphereInputs.ProperHomotopic (Set.range ClassicalInputs.quarterParam)
        (H.slice 1 '' Set.range ClassicalInputs.quarterParam) ∧
      ∃ x : Space, H.slice 1 x ≠ x := by
  obtain ⟨R, _, H, _, _, hn⟩ := supported_sphere_motion
  exact ⟨H, proper_homotopy_of_isotopy ClassicalInputs.quarterWitness H,
    ⟨chartMap ((R / 6 : ℝ) : ℂ), hn⟩⟩

end Topo.BranchRadialNormalizationSphereSanity
