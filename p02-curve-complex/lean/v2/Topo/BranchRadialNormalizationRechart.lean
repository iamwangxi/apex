import Topo.BranchRadialNormalizationSquare

/-! Coordinate changes of a branch-square chart, keeping the COVER MAP fixed.
Arbitrary changes of the target require a compatible change of the source;
they are not obtained by changing the target field alone. -/
noncomputable section
open Set Topology
namespace Topo.GenusTwoCoverInputs.BranchChart
open GenusTwo BranchRadialNormalization

def rechart {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (h k : ℂ ≃ₜ ℂ)
    (hh : h 0 = 0) (hk : k 0 = 0) (hsq : ∀ z, h (z ^ 2) = (k z) ^ 2) :
    BranchChart C.p w b where
  upstairs := Q.upstairs
  downstairs := Q.downstairs
  open_upstairs := Q.open_upstairs
  open_downstairs := Q.open_downstairs
  contains_w := Q.contains_w
  contains_b := Q.contains_b
  source := Q.source.trans k
  target := Q.target.trans h
  center_source := by simp only [Homeomorph.trans_apply, Q.center_source, hk]
  center_target := by simp only [Homeomorph.trans_apply, Q.center_target, hh]
  maps := Q.maps
  square y := by
    simp only [Homeomorph.trans_apply, Q.square]
    exact hsq _

theorem rechart_downMap {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (h k : ℂ ≃ₜ ℂ)
    (hh : h 0 = 0) (hk : k 0 = 0) (hsq : ∀ z, h (z ^ 2) = (k z) ^ 2) (z : ℂ) :
    (Q.rechart h k hh hk hsq).downMap z = Q.downMap (h.symm z) := rfl

theorem radial_twist_square (d : ℝ → ℝ) (s : ℝ) (z : ℂ) :
    twist d s (z ^ 2) = (twist (fun r ↦ d (r ^ 2) / 2) s z) ^ 2 := by
  simp only [twist, norm_pow, mul_pow]
  have hp : phase (s * d (‖z‖ ^ 2)) = (phase (s * (d (‖z‖ ^ 2) / 2))) ^ 2 := by
    simp only [pow_two]
    rw [← phase_add]
    congr 1
    ring
  rw [hp]

/-- The previously used radial rotations DO have an explicit square lift.
This changes both coordinates, not the projection or its branch points. -/
def radialRechart {C : Cover} {w : Space} {b : MarkedSphere.Space}
    (Q : BranchChart C.p w b) (d : ℝ → ℝ) (hd : Continuous d) (s : ℝ) :
    BranchChart C.p w b :=
  Q.rechart (twistHomeomorph d hd s)
    (twistHomeomorph (fun r ↦ d (r ^ 2) / 2)
      ((hd.comp (show Continuous (fun r : ℝ ↦ r ^ 2) by fun_prop)).div_const 2) s)
    (twist_center d s) (twist_center (fun r ↦ d (r ^ 2) / 2) s) (radial_twist_square d s)

/-- A base ambient isotopy and its BranchedIsotopyLifting lift transport an actual square chart
for the SAME projection. This is a proved compatibility mechanism, but its
statement does not supply an isotopy matching an arbitrary prescribed cone chart. -/
def transport {C : Cover} {w : Space} {m : MarkedSphere.Mark}
    (Q : BranchChart C.p w (MarkedSphere.mark m)) (hw : C.p w = MarkedSphere.mark m)
    (hl : UnbranchedHomotopyLifting) (H : AmbientIsotopy MarkedSphere.marks)
    (t : unitInterval) : BranchChart C.p w (MarkedSphere.mark m) := by
  let L := C.liftIsotopy hl H
  let A := (L.slice t).image Q.upstairs
  let B := (H.slice t).image Q.downstairs
  have hwW : w ∈ C.weierstrass := ⟨m, hw.symm⟩
  have hLw : L.slice t w = w := L.fixed t w hwW
  have hHm : H.slice t (MarkedSphere.mark m) = MarkedSphere.mark m :=
    H.fixed t _ ⟨m, rfl⟩
  have hwA : w ∈ L.slice t '' Q.upstairs := ⟨w, Q.contains_w, hLw⟩
  have hmB : MarkedSphere.mark m ∈ H.slice t '' Q.downstairs :=
    ⟨_, Q.contains_b, hHm⟩
  have hmaps : MapsTo C.p (L.slice t '' Q.upstairs) (H.slice t '' Q.downstairs) := by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨C.p y, Q.maps hy, (C.liftIsotopy_over hl H t y).symm⟩
  refine {
    upstairs := L.slice t '' Q.upstairs
    downstairs := H.slice t '' Q.downstairs
    open_upstairs := (L.slice t).isOpenMap _ Q.open_upstairs
    open_downstairs := (H.slice t).isOpenMap _ Q.open_downstairs
    contains_w := hwA
    contains_b := hmB
    source := A.symm.trans Q.source
    target := B.symm.trans Q.target
    center_source := ?_
    center_target := ?_
    maps := hmaps
    square := ?_ }
  · have he : A.symm ⟨w, hwA⟩ = ⟨w, Q.contains_w⟩ := by
      apply A.injective
      apply Subtype.ext
      rw [Homeomorph.apply_symm_apply]
      exact hLw.symm
    change Q.source (A.symm ⟨w, hwA⟩) = 0
    rw [he, Q.center_source]
  · have he : B.symm ⟨MarkedSphere.mark m, hmB⟩ = ⟨_, Q.contains_b⟩ := by
      apply B.injective
      apply Subtype.ext
      rw [Homeomorph.apply_symm_apply]
      exact hHm.symm
    change Q.target (B.symm ⟨MarkedSphere.mark m, hmB⟩) = 0
    rw [he, Q.center_target]
  · intro y
    let x := A.symm y
    have he : B ⟨C.p x.1, Q.maps x.2⟩ = ⟨C.p y.1, hmaps y.2⟩ := by
      apply Subtype.ext
      change H.slice t (C.p x.1) = C.p y.1
      rw [← C.liftIsotopy_over hl H t x.1]
      exact congrArg C.p (congrArg Subtype.val (A.apply_symm_apply y))
    change Q.target (B.symm ⟨C.p y.1, hmaps y.2⟩) = (Q.source x) ^ 2
    rw [← he, B.symm_apply_apply]
    exact Q.square x

theorem transport_downMap {C : Cover} {w : Space} {m : MarkedSphere.Mark}
    (Q : BranchChart C.p w (MarkedSphere.mark m)) (hw : C.p w = MarkedSphere.mark m)
    (hl : UnbranchedHomotopyLifting) (H : AmbientIsotopy MarkedSphere.marks)
    (t : unitInterval) (z : ℂ) :
    (Q.transport hw hl H t).downMap z = H.slice t (Q.downMap z) := rfl

end Topo.GenusTwoCoverInputs.BranchChart

namespace Topo.BranchRadialNormalizationPLRoute
open BranchRadialNormalization

def shear : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re, z.im + z.re⟩
  invFun z := ⟨z.re, z.im - z.re⟩
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.add Complex.continuous_re))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk (Complex.continuous_im.sub Complex.continuous_re))

theorem shear_center : shear 0 = 0 := by
  change (⟨0, 0 + 0⟩ : ℂ) = 0
  apply Complex.ext <;> norm_num

/-- Even a linear origin-fixing coordinate change need not be one of the
norm-preserving radial rotations constructed in the first BranchRadialNormalization round. -/
theorem shear_not_radial_twist (d : ℝ → ℝ) (s : ℝ) : twist d s ≠ shear := by
  intro he
  have hn := congrArg (fun f : ℂ → ℂ ↦ ‖f 1‖ ^ 2) he
  rw [norm_twist] at hn
  simp only [norm_sq_coordinates] at hn
  change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2 + (0 + 1) ^ 2 at hn
  norm_num at hn

end Topo.BranchRadialNormalizationPLRoute
