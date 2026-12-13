import Topo.BranchRadialNormalizationBranchNormalization

/-! Check the corrected PA notion directly on the constructed motions:
every interior parameter avoids ALL marks at EVERY time. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization
open MarkedSphere GenusTwoSphereInputs

theorem proper_homotopy_of_isotopy {Z : Set Space} (a : SegmentWitness Z)
    (H : AmbientIsotopy marks) : ProperHomotopic Z (H.slice 1 '' Z) := by
  let b := a.map (isotopySlice H 1)
  let F : C(unitInterval × unitInterval, Space) :=
    ⟨fun p ↦ H.slice p.2 (a.param p.1),
      H.continuous.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨a, b, rfl, rfl, F, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact H.at_zero _
  · intro s; rfl
  · intro t
    change H.slice t (a.param 0) = mark a.first
    rw [a.start]
    exact H.fixed t _ ⟨a.first, rfl⟩
  · intro t
    change H.slice t (a.param 1) = mark a.last
    rw [a.finish]
    exact H.fixed t _ ⟨a.last, rfl⟩
  · intro s t hs0 hs1 hm
    exact a.avoids s hs0 hs1 ((isotopySlice H t).mem_marks _ |>.mp hm)

theorem arc_class_preserved (a : Arc) (H : AmbientIsotopy marks) :
    ArcClass.mk a = ArcClass.mk (a.map (isotopySlice H 1)) :=
  (ArcClass.mk_eq_iff _ _).mpr ⟨H, rfl⟩

theorem interior_intersection_preserved (a b : Arc)
    (H K : AmbientIsotopy marks)
    (hi : H.slice 1 '' a.1 ∩ K.slice 1 '' b.1 = a.1 ∩ b.1) :
    (a.map (isotopySlice H 1)).interior ∩ (b.map (isotopySlice K 1)).interior =
      a.interior ∩ b.interior := by
  change (H.slice 1 '' a.1 \ marks) ∩ (K.slice 1 '' b.1 \ marks) =
    (a.1 \ marks) ∩ (b.1 \ marks)
  have he (A B M : Set Space) : (A \ M) ∩ (B \ M) = (A ∩ B) \ M := by
    ext x; simp only [mem_inter_iff, mem_sdiff]; tauto
  rw [he, he, hi]

theorem interior_count_preserved (a b : Arc)
    (H K : AmbientIsotopy marks)
    (hi : H.slice 1 '' a.1 ∩ K.slice 1 '' b.1 = a.1 ∩ b.1) :
    ((a.map (isotopySlice H 1)).interior ∩ (b.map (isotopySlice K 1)).interior).ncard =
      (a.interior ∩ b.interior).ncard := by
  rw [interior_intersection_preserved a b H K hi]

end Topo.BranchRadialNormalization
