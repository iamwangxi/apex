import Topo.SeparatingCurveGeometry

/-! The arithmetic and simplicial part of the one-holed-torus/Farey bridge. -/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.Farey

theorem det_zero_iff_equal (v w : Vertex) : det v.1 w.1 = 0 ↔ v = w := by
  constructor
  · intro hz
    obtain ⟨r, hr⟩ := v.2.1
    obtain ⟨s, hs⟩ := w.2.1
    let n := det w.1 r
    have hp : w.1.1 = n * v.1.1 := by
      dsimp [n, det] at *
      linear_combination -w.1.1 * hr + r.1 * hz
    have hq : w.1.2 = n * v.1.2 := by
      dsimp [n, det] at *
      linear_combination -w.1.2 * hr + r.2 * hz
    have hn : n * det v.1 s = 1 := by
      calc
        n * det v.1 s = det w.1 s := by
          dsimp only [det]
          rw [hp, hq]
          ring
        _ = 1 := hs
    have hsign : signEquivalent w.1 v.1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hn with hn | hn
      · left; exact Prod.ext (by simpa [hn] using hp) (by simpa [hn] using hq)
      · right; exact Prod.ext (by simpa [hn] using hp) (by simpa [hn] using hq)
    exact (Subtype.ext (normalized_unique w.2.2 v.2.2 hsign)).symm
  · rintro rfl
    simp [det, mul_comm]

theorem determinant_le_one_iff {v w : Vertex} (hne : v ≠ w) :
    (det v.1 w.1).natAbs ≤ 1 ↔ Adjacent v w := by
  have hn : (det v.1 w.1).natAbs ≠ 0 := by
    intro h
    exact hne ((det_zero_iff_equal v w).mp (Int.natAbs_eq_zero.mp h))
  change _ ↔ (det v.1 w.1).natAbs = 1
  omega

end Topo.Farey

namespace Topo.OneHoledTorus
open SurfaceCurves GenusTwoInputs
local instance (priority := 10000) vertexDecidableEq : DecidableEq Vertex := Classical.decEq _

/-- Boundary-parallel vertices are removed BEFORE constructing this complex. -/
def complex : Topo.Complex Vertex where
  faces := {s | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → intersection a.1 b.1 ≤ 1}
  empty_mem := by simp
  downward hst ht := fun a ha b hb hab ↦ ht a (hst ha) b (hst hb) hab

theorem complex_flag : complex.IsFlag := by
  intro s hs a ha b hb hab
  exact hs a ha b hb a (by simp) b (by simp) hab

theorem slope_edge (S : TorusSlopes) {c d : Vertex} (hcd : c ≠ d) :
    intersection c.1 d.1 ≤ 1 ↔ Topo.Farey.Adjacent (S.slope c) (S.slope d) := by
  rw [S.formula]
  exact (ENat.natCast_le_natCast (n :=
    (Topo.Farey.det (S.slope c).1 (S.slope d).1).natAbs) (m := 1)).trans
    (Topo.Farey.determinant_le_one_iff (fun h ↦ hcd (S.slope.injective h)))

/-- The one-holed-torus part of Lemma 6.6, from the classical slope theorem. -/
def fareyEquiv (S : TorusSlopes) :
    Topo.Complex.SimplicialEquiv complex Topo.Farey.complex where
  toFun := S.slope
  invFun := S.slope.symm
  map_mem := by
    intro s hs v hv w hw hvw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hw
    have hcd : c ≠ d := fun h ↦ hvw (congrArg S.slope h)
    exact (slope_edge S hcd).mp (hs c hc d hd hcd)
  inv_mem := by
    intro s hs c hc d hd hcd
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hvw : v ≠ w := fun h ↦ hcd (congrArg S.slope.symm h)
    apply (slope_edge S hcd).mpr
    simpa using hs v hv w hw hvw
  left_inv c _ := S.slope.symm_apply_apply c
  right_inv v _ := S.slope.apply_symm_apply v

theorem complex_contractible (S : TorusSlopes) : ContractibleSpace complex.Realization := by
  let : ContractibleSpace Topo.Farey.complex.Realization := Topo.Farey.contractible
  exact (fareyEquiv S).contractible

end Topo.OneHoledTorus
