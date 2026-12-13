import Topo.OctagonCWBallCoordinates
import Mathlib.Topology.CWComplex.Classical.Finite

/-! Characteristic partial equivalences in Mathlib's maximum-norm ball convention. -/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable
namespace Topo.GenusTwo.CWCertification
open OctagonCells

abbrev OpenBall (n : ℕ) := Metric.ball (0 : Fin n → ℝ) 1
abbrev ClosedBall (n : ℕ) := Metric.closedBall (0 : Fin n → ℝ) 1

def openToClosed {n : ℕ} (x : OpenBall n) : ClosedBall n :=
  ⟨x.1, Metric.ball_subset_closedBall x.2⟩

def extendCharacteristic {n : ℕ} (D : ClosedBall n → Space) (x : Fin n → ℝ) : Space :=
  if hx : x ∈ Metric.closedBall 0 1 then D ⟨x, hx⟩ else singularVertex

theorem extendCharacteristic_closed {n : ℕ} (D : ClosedBall n → Space)
    (x : ClosedBall n) : extendCharacteristic D x.1 = D x := by
  simp [extendCharacteristic, x.2]

def characteristicPartial {n : ℕ} {C : Set Space} (D : ClosedBall n → Space)
    (H : OpenBall n ≃ₜ C) (hH : ∀ x, D (openToClosed x) = (H x).1) :
    PartialEquiv (Fin n → ℝ) Space where
  toFun := extendCharacteristic D
  invFun y := if hy : y ∈ C then (H.symm ⟨y, hy⟩).1 else 0
  source := Metric.ball 0 1
  target := C
  map_source' x hx := by
    have he : extendCharacteristic D x = (H ⟨x, hx⟩).1 :=
      (extendCharacteristic_closed D (openToClosed ⟨x, hx⟩)).trans (hH _)
    rw [he]
    exact (H ⟨x, hx⟩).2
  map_target' y hy := by
    simp only [dite_eq_left hy]
    exact (H.symm ⟨y, hy⟩).2
  left_inv' x hx := by
    have he : extendCharacteristic D x = (H ⟨x, hx⟩).1 :=
      (extendCharacteristic_closed D (openToClosed ⟨x, hx⟩)).trans (hH _)
    rw [he]
    simp only [dite_eq_left (H ⟨x, hx⟩).2]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨x, hx⟩)
  right_inv' y hy := by
    simp only [dite_eq_left hy]
    change extendCharacteristic D (openToClosed (H.symm ⟨y, hy⟩)).1 = y
    rw [extendCharacteristic_closed D (openToClosed (H.symm ⟨y, hy⟩)), hH,
      H.apply_symm_apply]

theorem characteristicPartial_continuousOn {n : ℕ} {C : Set Space} (D : ClosedBall n → Space)
    (H : OpenBall n ≃ₜ C) (hH : ∀ x, D (openToClosed x) = (H x).1) (hD : Continuous D) :
    ContinuousOn (characteristicPartial D H hH) (Metric.closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply hD.congr
  intro x
  exact (extendCharacteristic_closed D x).symm

theorem characteristicPartial_continuousOn_symm {n : ℕ} {C : Set Space}
    (D : ClosedBall n → Space) (H : OpenBall n ≃ₜ C)
    (hH : ∀ x, D (openToClosed x) = (H x).1) :
    ContinuousOn (characteristicPartial D H hH).symm C := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_subtype_val.comp H.symm.continuous).congr
  intro y
  simp [characteristicPartial, PartialEquiv.symm, y.2]

def lineLinearEquiv : (Fin 1 → ℝ) ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ

def realBallInterval : Metric.ball (0 : ℝ) 1 ≃ₜ OpenEdge where
  toFun x := ⟨(x.1 + 1) / 2, by
    have hx : |x.1| < 1 := by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using x.2
    exact ⟨by linarith [(abs_lt.mp hx).1], by linarith [(abs_lt.mp hx).2]⟩⟩
  invFun t := ⟨2 * t.1 - 1, by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [t.2.1, t.2.2]⟩
  left_inv x := Subtype.ext (by ring)
  right_inv t := Subtype.ext (by ring)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def edgeBallHomeomorph (j : Fin 4) : OpenBall 1 ≃ₜ edgeCell j :=
  ((openBallHomeomorph lineLinearEquiv).trans realBallInterval).trans (edgeHomeomorph j)

def edgeClosedTime (x : ClosedBall 1) : unitInterval :=
  ⟨((closedBallHomeomorph lineLinearEquiv x).1 + 1) / 2, by
    have hx : |(closedBallHomeomorph lineLinearEquiv x).1| ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using
        (closedBallHomeomorph lineLinearEquiv x).2
    exact ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩⟩

def edgeClosedMap (j : Fin 4) (x : ClosedBall 1) : Space :=
  projectedEdge (positiveSide j) (edgeClosedTime x)

theorem edgeClosedMap_continuous (j : Fin 4) : Continuous (edgeClosedMap j) := by
  apply (projectedEdge_continuous _).comp
  unfold edgeClosedTime
  fun_prop

theorem edgeClosedMap_restriction (j : Fin 4) (x : OpenBall 1) :
    edgeClosedMap j (openToClosed x) = (edgeBallHomeomorph j x).1 := rfl

def faceBallHomeomorph : OpenBall 2 ≃ₜ faceCell := planeOpenBall.trans faceHomeomorph

def faceClosedMap (x : ClosedBall 2) : Space := projection (planeClosedBall x)

theorem faceClosedMap_continuous : Continuous faceClosedMap :=
  projection_continuous.comp planeClosedBall.continuous

theorem faceClosedMap_restriction (x : OpenBall 2) :
    faceClosedMap (openToClosed x) = (faceBallHomeomorph x).1 := rfl

def vertexBallHomeomorph : OpenBall 0 ≃ₜ ({singularVertex} : Set Space) := by
  letI : Unique (OpenBall 0) := {
    default := ⟨0, by simp⟩
    uniq x := Subsingleton.elim x _ }
  letI : Unique ({singularVertex} : Set Space) := {
    default := ⟨singularVertex, rfl⟩
    uniq x := Subtype.ext (Set.mem_singleton_iff.mp x.2) }
  exact Homeomorph.homeomorphOfUnique _ _

def vertexClosedMap (_ : ClosedBall 0) : Space := singularVertex

theorem vertexClosedMap_restriction (x : OpenBall 0) :
    vertexClosedMap (openToClosed x) = (vertexBallHomeomorph x).1 :=
  (Set.mem_singleton_iff.mp (vertexBallHomeomorph x).2).symm

def edgePartial (j : Fin 4) : PartialEquiv (Fin 1 → ℝ) Space :=
  characteristicPartial (edgeClosedMap j) (edgeBallHomeomorph j) (edgeClosedMap_restriction j)

def facePartial : PartialEquiv (Fin 2 → ℝ) Space :=
  characteristicPartial faceClosedMap faceBallHomeomorph faceClosedMap_restriction

def vertexPartial : PartialEquiv (Fin 0 → ℝ) Space :=
  characteristicPartial vertexClosedMap vertexBallHomeomorph vertexClosedMap_restriction

theorem facePartial_closedImage : facePartial '' Metric.closedBall 0 1 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨z, hz⟩ := projection_surjective x
  obtain ⟨p, hp⟩ := planeClosedBall.surjective z
  refine ⟨p.1, p.2, ?_⟩
  change extendCharacteristic faceClosedMap p.1 = x
  rw [extendCharacteristic_closed faceClosedMap p]
  exact congrArg projection hp |>.trans hz

end Topo.GenusTwo.CWCertification
