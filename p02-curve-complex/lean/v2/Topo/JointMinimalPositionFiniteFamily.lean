import Topo.JointMinimalPositionJointPosition

/-! The joint representatives are usable on actual finite vertex images.
Shared image vertices share one representative; distinct incompatible image
vertices may cross. The base vertex is omitted from the crossing obstacles. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.JointMinimalPosition
open ClassicalInputs FiniteSurgeryChain Complex.FiniteSurgeryChain
local instance (priority := 10000) jointMinimalPositionFamilyDecidableEq : DecidableEq Vertex :=
  Classical.decEq Vertex

def finiteVertexImage (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A) :
    Finset Vertex := (finiteLabels F hF).image f.toFun

theorem mem_finiteVertexImage_iff (F : Complex Vertex) (hF : F.faces.Finite)
    (f : VertexMap F A) (v : Vertex) :
    v ∈ finiteVertexImage F hF f ↔ ∃ u, {u} ∈ F.faces ∧ f.toFun u = v := by
  simp only [finiteVertexImage, Finset.mem_image, mem_finiteLabels_iff]

theorem face_image_subset (F : Complex Vertex) (hF : F.faces.Finite)
    (f : VertexMap F A) {s : Finset Vertex} (hs : s ∈ F.faces) :
    s.image f.toFun ⊆ finiteVertexImage F hF f := by
  exact Finset.image_subset_image (face_subset_finiteLabels F hF s hs)

/-- Direct application to the finite image used by the existing FiniteSurgeryChain surgery
framework. No hypothesis that this image is itself a face is inserted. -/
theorem finite_map_joint_minimal (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (β : EssentialArc)
    (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A) :
    Nonempty (JointMinimalFamily ht hg β (finiteVertexImage F hF f)) :=
  joint_minimal_representatives ht hg ci cl hm β (finiteVertexImage F hF f)

namespace JointMinimalFamily
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {s : Finset Vertex} (J : JointMinimalFamily ht hg β s)

theorem class_eq_on {v : Vertex} (hv : v ∈ s) : classOf (J.rep v) = v :=
  J.class_eq v (Finset.mem_insert_of_mem hv)

theorem transverse_base {v : Vertex} (hv : v ∈ s) (hn : v ≠ classOf β) :
    FiniteCrossings (J.rep v).1 β.1 := by
  have h := J.transverse v (Finset.mem_insert_of_mem hv) _ (Finset.mem_insert_self _ _) hn
  rw [J.base_fixed] at h
  exact h

theorem rank_zero_iff_disjoint {v : Vertex} (hv : v ∈ s) (hn : v ≠ classOf β) :
    crossingRank ht hg β v = 0 ↔ Disjoint (J.rep v).1.interior β.1.interior := by
  rw [← J.minimal v hv hn]
  exact crossingCount_eq_zero_iff (J.transverse_base hv hn)

/-- Every old face in this family uses the same representatives. This is a
restriction of the family, not an independent representative choice per face. -/
theorem realizes_face {t : Finset Vertex} (hts : t ⊆ s) (htA : t ∈ A.faces) :
    (∀ v ∈ t, classOf (J.rep v) = v) ∧
      ∀ v ∈ t, ∀ w ∈ t, v ≠ w → Disjoint (J.rep v).1.interior (J.rep w).1.interior := by
  refine ⟨fun v hv ↦ J.class_eq_on (hts hv), ?_⟩
  intro v hv w hw hn
  apply J.compatible v (Finset.mem_insert_of_mem (hts hv)) w
    (Finset.mem_insert_of_mem (hts hw)) hn
  exact A.downward (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hv, hw]) htA

def activeLabels (_J : JointMinimalFamily ht hg β s) : Finset Vertex := s.erase (classOf β)

theorem active_transverse (v : {v : Vertex // v ∈ J.activeLabels}) :
    FiniteCrossings β.1 (J.rep v.1).1 := by
  have hv := Finset.mem_erase.mp v.2
  exact (J.transverse_base hv.2 hv.1).symm

/-- The whole crossing union is finite, although the obstacle family can
contain intersections between incompatible classes. -/
theorem active_union_finite :
    (β.1.interior ∩ ⋃ v : {v : Vertex // v ∈ J.activeLabels}, (J.rep v.1).1.interior).Finite := by
  have he : (β.1.interior ∩ ⋃ v : {v : Vertex // v ∈ J.activeLabels}, (J.rep v.1).1.interior) =
      ⋃ v : {v : Vertex // v ∈ J.activeLabels}, β.1.interior ∩ (J.rep v.1).1.interior := by
    ext x
    simp
  rw [he]
  exact Set.finite_iUnion (fun v ↦ (J.active_transverse v).1)

/-- Feed the new representatives into FiniteSurgeryChain's first-crossing theorem without
inventing an ArcSystem for the non-disjoint full family. -/
theorem first_crossing (w : SegmentWitness β.1.1)
    (hn : (β.1.interior ∩ ⋃ v : {v : Vertex // v ∈ J.activeLabels},
      (J.rep v.1).1.interior).Nonempty) :
    ∃ t : unitInterval, ∃ v : {v : Vertex // v ∈ J.activeLabels},
      t ≠ 0 ∧ t ≠ 1 ∧ w.param t ∈ β.1.interior ∩ (J.rep v.1).1.interior ∧
      (∀ u : unitInterval, u < t → ∀ v : {v : Vertex // v ∈ J.activeLabels},
        w.param u ∉ (J.rep v.1).1.interior) ∧
      0 < crossingRank ht hg β v.1 := by
  obtain ⟨t, v, ht0, ht1, hhit, hbefore⟩ :=
    first_crossing_of_family (fun v : {v : Vertex // v ∈ J.activeLabels} ↦ (J.rep v.1).1)
      β.1 w J.active_transverse hn
  refine ⟨t, v, ht0, ht1, hhit, hbefore, ?_⟩
  apply Nat.pos_of_ne_zero
  intro hz
  have hv := Finset.mem_erase.mp v.2
  have hd := (J.rank_zero_iff_disjoint hv.2 hv.1).mp hz
  exact Set.disjoint_left.mp hd hhit.2 hhit.1

end JointMinimalFamily
end Topo.MarkedSphere.JointMinimalPosition
