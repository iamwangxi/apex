import Topo.PolygonVertexChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Holomorphic coordinate changes implementing the actual reversed arc pairing. -/
noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace Topo.GenusTwo.HolomorphicCoordinates

def seamFactor (k : Fin 8) : ℂ :=
  Complex.exp ((2 * Real.pi * ((k : ℝ) + (mate k : ℝ) + 1) / 8 : ℝ) * Complex.I)

def seamExchange (k : Fin 8) (z : ℂ) : ℂ := seamFactor k / z

theorem seamFactor_ne_zero (k : Fin 8) : seamFactor k ≠ 0 := Complex.exp_ne_zero _

theorem seamFactor_norm (k : Fin 8) : ‖seamFactor k‖ = 1 := by
  simp [seamFactor, Complex.norm_exp]

theorem edge_coe (k : Fin 8) (t : unitInterval) :
    (edge k t).1 = Complex.exp ((2 * Real.pi * ((k : ℝ) + t) / 8 : ℝ) * Complex.I) := by
  simp [edge, boundaryPoint, Circle.coe_exp]

/-- The angle is the sum of the paired endpoint angles, including the reversal offset. -/
theorem seamExchange_edge (k : Fin 8) (t : unitInterval) :
    seamExchange k (edge k t).1 = (edge (mate k) (unitInterval.symm t)).1 := by
  rw [seamExchange, seamFactor, edge_coe, edge_coe, ← Complex.exp_sub]
  congr 1
  rw [unitInterval.coe_symm_eq]
  push_cast
  ring

theorem seamExchange_involutive (k : Fin 8) (z : ℂ) :
    seamExchange k (seamExchange k z) = z := by
  simp [seamExchange, seamFactor_ne_zero]

theorem seamExchange_norm (k : Fin 8) (z : ℂ) :
    ‖seamExchange k z‖ = ‖z‖⁻¹ := by
  rw [seamExchange, norm_div, seamFactor_norm, one_div]

/-- It takes the punctured open disk to the exterior of the closed disk. -/
theorem seamExchange_exterior (k : Fin 8) {z : ℂ} (hz : z ≠ 0) (hinside : ‖z‖ < 1) :
    1 < ‖seamExchange k z‖ := by
  rw [seamExchange_norm]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hinside

theorem seamExchange_boundary (k : Fin 8) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖seamExchange k z‖ = 1 := by rw [seamExchange_norm, hz, inv_one]

theorem seamExchange_hasDerivAt (k : Fin 8) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (seamExchange k) (-seamFactor k / z ^ 2) z := by
  convert (hasDerivAt_inv hz).const_mul (seamFactor k) using 1 <;>
    first | rfl | simp [div_eq_mul_inv, neg_mul, mul_neg]

theorem seamExchange_derivative_ne_zero (k : Fin 8) {z : ℂ} (hz : z ≠ 0) :
    -seamFactor k / z ^ 2 ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (seamFactor_ne_zero k)) (pow_ne_zero 2 hz)

theorem seamExchange_contDiffOn (k : Fin 8) (n : ℕ∞ω) :
    ContDiffOn ℂ n (seamExchange k) {0}ᶜ := by
  exact contDiffOn_const.div contDiffOn_id (fun z hz ↦ hz)

theorem seamExchange_differentiableOn (k : Fin 8) :
    DifferentiableOn ℂ (seamExchange k) {0}ᶜ := by
  intro z hz
  exact (seamExchange_hasDerivAt k hz).differentiableAt.differentiableWithinAt

def seamPartialHomeomorph (k : Fin 8) : OpenPartialHomeomorph ℂ ℂ where
  toFun := seamExchange k
  invFun := seamExchange k
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' z hz := div_ne_zero (seamFactor_ne_zero k) hz
  map_target' z hz := div_ne_zero (seamFactor_ne_zero k) hz
  left_inv' z _ := seamExchange_involutive k z
  right_inv' z _ := seamExchange_involutive k z
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := (seamExchange_contDiffOn k 0).continuousOn
  continuousOn_invFun := (seamExchange_contDiffOn k 0).continuousOn

/-- The arc inversion is in Mathlib's analytic coordinate-change groupoid. -/
theorem seamPartialHomeomorph_mem_analyticGroupoid (k : Fin 8) :
    seamPartialHomeomorph k ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  have hs : (seamPartialHomeomorph k).symm = seamPartialHomeomorph k := rfl
  constructor
  · simpa [contDiffPregroupoid, seamPartialHomeomorph, Function.comp_def]
      using seamExchange_contDiffOn k ω
  · rw [hs]
    simpa [contDiffPregroupoid, seamPartialHomeomorph, Function.comp_def]
      using seamExchange_contDiffOn k ω

/-- The standard interface to be certified by a complete analytic atlas. -/
def AnalyticAtlasExists : Prop :=
  ∃ C : ChartedSpace ℂ Space, letI := C; IsManifold 𝓘(ℂ) ω Space

end Topo.GenusTwo.HolomorphicCoordinates
