import Topo.JordanBudgetAssembly

/-! Integer coordinates are preserved in the LOCAL punctured-disk path
quotient. No injectivity into the sphere's ambient-isotopy quotient is asserted. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch MarkedSphere ClassicalInputs Geometry

variable {D : Set Space}

theorem TwoPatch.pullSpoke_spoke_path (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) (n : ℤ) :
    (P.pullSpoke x i f (P.spoke x i f n)).path = (standardSimpleSpoke n).path := by
  ext t
  let c := f.toCoordinates
  have he : (P.spoke x i f n).pull c t =
      puncturedToDisk ((standardSimpleSpoke n).path t) :=
    c.injective ((P.spoke x i f n).map_pull c t)
  exact congrArg (Subtype.val : ClosedDisk → ℂ) he

@[simp] theorem TwoPatch.spoke_coordinate (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) (n : ℤ) :
    simpleSpokeCoordinate (P.pullSpoke x i f (P.spoke x i f n)) = n := by
  have he := (simpleSpokeCoordinate_eq_iff
    (P.pullSpoke x i f (P.spoke x i f n)) (standardSimpleSpoke n)).mpr
      (by rw [P.pullSpoke_spoke_path])
  simpa using he

theorem TwoPatch.spoke_local_classes_distinct (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) {n m : ℤ} (hnm : n ≠ m) :
    Quotient.mk simpleSpokeSetoid (P.pullSpoke x i f (P.spoke x i f n)) ≠
      Quotient.mk simpleSpokeSetoid (P.pullSpoke x i f (P.spoke x i f m)) := by
  intro he
  have hc := congrArg simpleSpokeClass_equiv he
  change simpleSpokeCoordinate (P.pullSpoke x i f (P.spoke x i f n)) =
    simpleSpokeCoordinate (P.pullSpoke x i f (P.spoke x i f m)) at hc
  exact hnm (by simpa using hc)

end Topo.DiskArc.JordanDiskCharts.Patch
