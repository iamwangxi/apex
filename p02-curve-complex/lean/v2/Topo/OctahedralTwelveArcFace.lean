import Topo.OctahedralArcGeometry
import Topo.ArcFaceSharpBound
import Topo.PLBigonSurgerySpectatorSurgery

/-! A concrete twelve-vertex face shared by A and X, and their exact
maximum simplex size under the existing classical inputs. -/

noncomputable section
open Set Topology

namespace Topo.OctahedralTwelveArcFace
open MarkedSphere ClassicalInputs OctahedralArcGeometry
attribute [local instance] Classical.propDecidable

def representative (c2b : ArcNonseparation) (e : Edge) : EssentialArc :=
  ⟨arc e, nonloop_essential (arcNonseparation_to_sphere c2b) (arc e)
    ((arc e).nonloop_iff_segment.mpr ⟨witness e⟩)⟩

def vertex (c2b : ArcNonseparation) (e : Edge) : MarkedSphere.Vertex :=
  classOf (representative c2b e)

theorem vertex_ends (c2b : ArcNonseparation) (e : Edge) :
    (vertex c2b e).ends = {e.1.1, e.1.2} := arc_ends e

theorem vertex_nonloop (c2b : ArcNonseparation) (e : Edge) : ¬ (vertex c2b e).Loop := by
  change ¬ (arc e).Loop
  exact (arc e).nonloop_iff_segment.mpr ⟨witness e⟩

theorem vertex_injective (c2b : ArcNonseparation) : Function.Injective (vertex c2b) := by
  intro e f h
  apply pair_injective
  simpa only [vertex_ends] using congrArg MarkedSphere.Vertex.ends h

def face (c2b : ArcNonseparation) : Finset MarkedSphere.Vertex :=
  Finset.univ.image (vertex c2b)

theorem face_card (c2b : ArcNonseparation) : (face c2b).card = 12 := by
  rw [face, Finset.card_image_of_injective _ (vertex_injective c2b), Finset.card_univ,
    edge_card]

theorem mem_face (c2b : ArcNonseparation) (v : MarkedSphere.Vertex) :
    v ∈ face c2b ↔ ∃ e : Edge, vertex c2b e = v := by simp [face]

theorem face_mem_A (c2b : ArcNonseparation) : face c2b ∈ A.faces := by
  let r : MarkedSphere.Vertex → EssentialArc := fun v ↦
    if h : ∃ e : Edge, vertex c2b e = v then representative c2b (Classical.choose h)
    else v.rep
  refine ⟨r, ?_, ?_⟩
  · intro v hv
    have h := (mem_face c2b v).mp hv
    simp only [r, dite_eq_left h]
    exact Classical.choose_spec h
  · intro v hv w hw hne
    have h := (mem_face c2b v).mp hv
    have h' := (mem_face c2b w).mp hw
    have he : Classical.choose h ≠ Classical.choose h' := by
      intro he
      apply hne
      exact (Classical.choose_spec h).symm.trans
        ((congrArg (vertex c2b) he).trans (Classical.choose_spec h'))
    simp only [r, dite_eq_left h, dite_eq_left h']
    exact interiors_disjoint _ _ he

theorem face_mem_X (c2b : ArcNonseparation) : face c2b ∈ X.faces := by
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨e, rfl⟩ := (mem_face c2b v).mp hv
    exact vertex_nonloop c2b e
  · intro v hv w hw hne
    obtain ⟨e, rfl⟩ := (mem_face c2b v).mp hv
    obtain ⟨f, rfl⟩ := (mem_face c2b w).mp hw
    have hef : e ≠ f := fun he ↦ hne (congrArg (vertex c2b) he)
    refine ⟨⟨representative c2b e, representative c2b f, rfl, rfl,
      interiors_disjoint e f hef⟩, ?_⟩
    intro he
    exact hef (pair_injective (by simpa only [vertex_ends] using he))

/-- The same explicit face witnesses both lower bounds. -/
theorem exists_common_twelve_face (c2b : ArcNonseparation) :
    ∃ s : Finset MarkedSphere.Vertex, s ∈ A.faces ∧ s ∈ X.faces ∧ s.card = 12 :=
  ⟨face c2b, face_mem_A c2b, face_mem_X c2b, face_card c2b⟩

/-- Exact maximum face size twelve, i.e. dim A = 11. -/
theorem arcComplex_maximum_face_size
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit) :
    (∀ s ∈ A.faces, s.card ≤ 12) ∧ ∃ s ∈ A.faces, s.card = 12 :=
  ⟨ArcFaceSharpBound.face_card_le_twelve c1 c1r c3 c2a c4i c4ls,
    ⟨face c2b, face_mem_A c2b, face_card c2b⟩⟩

/-- X's clique definition is realized simultaneously using the existing
PLBigonSurgery disk inputs, so its face bound follows from A's bound. -/
theorem X_face_card_le_twelve
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ X.faces) : s.card ≤ 12 := by
  apply ArcFaceSharpBound.face_card_le_twelve c1 c1r c3 c2a c4i c4ls s
  rw [← stage_zero_eq_X c1 c5g c5c
    (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)] at hs
  exact hs.1

/-- Exact maximum face size twelve, i.e. dim X = 11. -/
theorem X_maximum_face_size
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander) :
    (∀ s ∈ X.faces, s.card ≤ 12) ∧ ∃ s ∈ X.faces, s.card = 12 :=
  ⟨X_face_card_le_twelve c1 c1r c3 c2a c4i c4ls c5g c5c properArc alexander,
    ⟨face c2b, face_mem_X c2b, face_card c2b⟩⟩

end Topo.OctahedralTwelveArcFace
