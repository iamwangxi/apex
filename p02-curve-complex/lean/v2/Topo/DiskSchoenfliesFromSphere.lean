import Topo.PLBigonSurgeryEmbeddedDisk
import Topo.PLBigonSurgeryComplement
import Topo.SubsurfaceCurveGeometry

/-!
# Disk Schoenflies from sphere Schoenflies

Every embedded circle in the closed complex unit disk bounds an embedded disk
in that same disk. The only retained classical input is sphere Schoenflies.
The circle may meet the boundary of the ambient disk.
-/

noncomputable section
open Set Topology

namespace Topo.DiskSchoenfliesFromSphere
open MarkedSphere ClassicalInputs SurfaceCurves

/-- Sphere Schoenflies implies the original disk Schoenflies input, including
circles that meet the boundary of the ambient closed disk. -/
theorem diskSchoenflies_of_jordan (c2a : JordanSchoenflies) :
    StandardSubsurfaceCurves.DiskSchoenflies := by
  intro Z hZ
  obtain ⟨w⟩ := hZ
  let e : C(GenusTwo.Disk, Space) :=
    ⟨GenusTwoPreimages.planeSphereMap ∘ Subtype.val,
      GenusTwoPreimages.planeSphereMap.continuous.comp continuous_subtype_val⟩
  have he : IsEmbedding e :=
    GenusTwoPreimages.planeSphereMap_openEmbedding.isEmbedding.comp IsEmbedding.subtypeVal
  let D : Set Space := Set.range e
  obtain ⟨⟨P⟩, _, _⟩ := PLBigonSurgery.diskPatch_of_embedding c2a e he.injective
  obtain ⟨E, ⟨Pext⟩, _, hE, _⟩ := PLBigonSurgery.exists_complement_patch c2a P
  have hconn : IsConnected Dᶜ := by
    rw [← hE]
    exact PLBigonSurgery.diskPatch_isConnected_interior Pext
  have hcircle : Nonempty (JordanSides (e '' Z)) := by
    have h := c2a ⟨e ∘ w.param, he.continuous.comp w.embedding.continuous⟩
      (he.injective.comp w.embedding.injective)
    simpa only [ContinuousMap.coe_mk, Set.range_comp, w.image] using h
  obtain ⟨J⟩ := hcircle
  have hcover : Dᶜ ⊆ J.side false ∪ J.side true := by
    rw [J.cover]
    rintro x hx ⟨z, _, rfl⟩
    exact hx ⟨z, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, Dᶜ ⊆ J.side b := by
    rcases hconn.isPreconnected.subset_or_subset (J.open_side false)
      (J.open_side true) J.disjoint hcover with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hside : J.side (!b) ⊆ D := by
    intro x hx
    by_contra hxD
    exact Set.disjoint_left.mp (J.side_disjoint_other b) (hb hxD) hx
  have hclosed : closure (J.side (!b)) ⊆ D :=
    closure_minimal hside P.closed
  let q := DiskArc.Patch.patchCoordinates (J.diskPatch (!b))
  have hq : IsEmbedding q.map := q.map.continuous.isClosedEmbedding q.injective |>.isEmbedding
  have hqr : Set.range q.map ⊆ Set.range e := by
    rintro x ⟨z, rfl⟩
    exact hclosed (q.equiv z).2
  obtain ⟨g, hg, hfactor⟩ := StandardSubsurfaceCurves.embedding_factor e he q.map hq hqr
  refine ⟨g, hg, ?_⟩
  apply Set.image_injective.mpr he.injective
  rw [Set.image_image]
  have hmaps : (fun z ↦ e (g z)) = q.map := funext hfactor
  rw [hmaps]
  exact (PLBigonSurgery.diskPatch_frontier_eq (J.diskPatch (!b))).trans
    (J.frontier_closure_side (!b))

end Topo.DiskSchoenfliesFromSphere

set_option pp.fullNames true in
set_option pp.proofs false in
#print Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan

#print axioms Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan

-- Check the original input and its expanded result without adding declarations.
#check (Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan :
  Topo.ClassicalInputs.JordanSchoenflies → Topo.StandardSubsurfaceCurves.DiskSchoenflies)

#check (Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan :
  Topo.ClassicalInputs.JordanSchoenflies →
    ∀ Z : Set Topo.GenusTwo.Disk,
      Nonempty (Topo.SurfaceCurves.CircleWitness Z) →
        ∃ f : Topo.GenusTwo.Disk → Topo.GenusTwo.Disk,
          IsEmbedding f ∧ f '' Topo.GenusTwo.diskBoundary = Z)
