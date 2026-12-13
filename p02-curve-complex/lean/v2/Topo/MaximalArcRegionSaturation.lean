import Topo.MarkedComplementArcExistence
import Topo.SimpleSphereTriangulationFaces

/-! A maximal X face uses every distinct endpoint pair which can be
joined inside one of its actual complementary regions. -/

noncomputable section
open Set Topology

namespace Topo.MaximalArcRegionSaturation
open MarkedSphere ClassicalInputs RealRibbon SimpleSphereTriangulationFaces
attribute [local instance] Classical.propDecidable

/-- Keep the PL witness discarded by the older FaceData selection. -/
structure TamedFaceData (s : Finset MarkedSphere.Vertex) extends ConditionalCurveContractibility.FaceData s where
  pl : ∀ e, OctahedralPL (certificate.tamedSystem.arc e).1

theorem tamedFaceData_exists
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (s : Finset MarkedSphere.Vertex) (hs : s ∈ A.faces) : Nonempty (TamedFaceData s) := by
  obtain ⟨G, hc, he⟩ := face_arcSystem s hs
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  exact ⟨⟨⟨G, C, hc, he, Topo.OpenEdgeFlatness.openEdgeLocalFlatness _ C.tamedSystem hPL⟩, hPL⟩⟩

namespace TamedFaceData
variable {s : Finset MarkedSphere.Vertex} (D : TamedFaceData s)

def tamedRepresentative (e : Budget.LocalEdge s) : EssentialArc :=
  ⟨D.certificate.tamedSystem.arc e,
    (isotopic_essential (show AmbientIsotopic marks (D.system.arc e).1
      (D.certificate.tamedSystem.arc e).1 from ⟨D.certificate.motion, rfl⟩)).mp (D.essential e)⟩

theorem tamedRepresentative_class (e : Budget.LocalEdge s) :
    classOf (D.tamedRepresentative e) = e.1 := by
  apply Subtype.ext
  exact ((ArcClass.mk_eq_iff (D.system.arc e) (D.certificate.tamedSystem.arc e)).mpr
    ⟨D.certificate.motion, rfl⟩).symm.trans (D.classes e)

theorem insert_region_arc (hs : s ∈ X.faces) (a : EssentialArc) (ha : ¬ a.1.Loop)
    (f : Fin D.certificate.faceCount)
    (hi : a.1.interior ⊆ D.certificate.complement.face f)
    (hp : ∀ v ∈ s, a.1.ends ≠ v.ends) : insert (classOf a) s ∈ X.faces := by
  have hd (e : Budget.LocalEdge s) : Disjoint a.1.interior (D.tamedRepresentative e).1.interior := by
    apply Set.disjoint_left.mpr
    intro x hx he
    exact D.certificate.complement.face_subset f (hi hx)
      (Or.inl (Set.mem_iUnion.mpr ⟨e, he.1⟩))
  have hpair (v : MarkedSphere.Vertex) (hv : v ∈ s) :
      InteriorDisjoint (classOf a) v ∧ (classOf a).ends ≠ v.ends := by
    let e : Budget.LocalEdge s := ⟨v, hv⟩
    exact ⟨⟨a, D.tamedRepresentative e, rfl, D.tamedRepresentative_class e, hd e⟩, hp v hv⟩
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact ha
    · exact hs.1 v hv
  · intro v hv w hw hne
    rcases Finset.mem_insert.mp hv with rfl | hv <;>
      rcases Finset.mem_insert.mp hw with rfl | hw
    · exact False.elim (hne rfl)
    · exact hpair w hw
    · exact ⟨(hpair v hv).1.symm, (hpair v hv).2.symm⟩
    · exact hs.2 v hv w hw hne

/-- Failure to find a diagonal with a new endpoint pair is a real
saturation condition, rather than permission to stop the augmentation proof. -/
theorem maximal_cofacial_pair_present (c2b : ArcNonseparation) (hs : MaximalFace s)
    (f : Fin D.certificate.faceCount) (p q : Mark) (hpq : p ≠ q)
    (hp : mark p ∈ closure (D.certificate.complement.face f))
    (hq : mark q ∈ closure (D.certificate.complement.face f)) :
    ∃ v ∈ s, v.ends = {p, q} := by
  by_contra hn
  obtain ⟨a, ha, hi⟩ := MarkedComplementArcExistence.essential_arc_in_region
    D.certificate.tamedSystem D.certificate.tamed_tight D.pl
    (D.certificate.complement.open_face f) (D.certificate.complement.connected_face f)
    (D.certificate.complement.face_subset f)
    (fun y hy ↦ D.certificate.complement.component f hy) c2b p q hpq hp hq
  have hfresh : ∀ v ∈ s, a.1.ends ≠ v.ends := by
    intro v hv he
    exact hn ⟨v, hv, he.symm.trans ha⟩
  have hnew : classOf a ∉ s := by
    intro hv
    exact hfresh (classOf a) hv rfl
  have hnonloop : ¬ a.1.Loop := by
    change ¬ a.1.ends.card = 1
    rw [ha, Finset.card_pair hpq]
    omega
  have hins := D.insert_region_arc hs.1 a hnonloop f hi hfresh
  have heq := hs.2 (insert (classOf a) s) hins (Finset.subset_insert _ _)
  exact hnew (heq ▸ Finset.mem_insert_self _ _)

end TamedFaceData

theorem maximal_face_nonempty (c2b : ArcNonseparation)
    (s : Finset MarkedSphere.Vertex) (hs : MaximalFace s) : s.Nonempty := by
  by_contra hn
  have hsz := Finset.not_nonempty_iff_eq_empty.mp hn
  obtain ⟨t, _, ht, hc⟩ := OctahedralTwelveArcFace.exists_common_twelve_face c2b
  have heq := hs.2 t ht (by rw [hsz]; exact Finset.empty_subset _)
  have hcard := congrArg Finset.card heq
  rw [hsz, Finset.card_empty, hc] at hcard
  omega

namespace TamedFaceData
variable {s : Finset MarkedSphere.Vertex} (D : TamedFaceData s)

/-- An unused mark gives a new endpoint pair inside its complementary
region, so maximality forces the full vertex set B. -/
theorem maximal_uses_all_marks (c2b : ArcNonseparation) (hs : MaximalFace s) :
    D.certificate.tamedSystem.vertices = (Finset.univ : Finset Mark) := by
  have hn := maximal_face_nonempty c2b s hs
  let : Nonempty (Budget.LocalEdge s) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
  apply Finset.eq_univ_of_forall
  intro p
  by_contra hp
  let f := D.certificate.complement.unusedFace p
  have hpf : mark p ∈ D.certificate.complement.face f :=
    D.certificate.complement.unusedFace_spec hp
  obtain ⟨d, hd⟩ : ∃ d, D.certificate.complement.side d = f := by
    rcases D.certificate.complement.ribbon_face_incident D.certificate.tamed_tight f with hz | hd
    · have hc : 0 < Fintype.card (Budget.LocalEdge s) := Fintype.card_pos
      omega
    · exact hd
  have he : d.1 ∈ D.certificate.complement.faceEdges f := by
    apply (D.certificate.complement.mem_faceEdges f d.1).mpr
    cases hbool : d.2
    · exact Or.inl (by simpa only [← hbool, Prod.eta] using hd)
    · exact Or.inr (by simpa only [← hbool, Prod.eta] using hd)
  have hcard := (D.certificate.tamedSystem.arc d.1).ends_card
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (show 0 < (D.certificate.tamedSystem.arc d.1).ends.card by omega)
  have hqv := D.certificate.tamedSystem.endpoints_mem d.1 hq
  have hpq : p ≠ q := fun h ↦ hp (h.symm ▸ hqv)
  have hqf : mark q ∈ closure (D.certificate.complement.face f) := by
    apply frontier_subset_closure
    rw [D.certificate.complement.face_frontier_eq_edges D.certificate.tamed_tight D.flat]
    exact Set.mem_iUnion.mpr ⟨d.1, Set.mem_iUnion.mpr
      ⟨he, (mem_endpoints _ _).mp hq⟩⟩
  obtain ⟨v, hv, hve⟩ := D.maximal_cofacial_pair_present c2b hs f p q hpq
    (subset_closure hpf) hqf
  let e : Budget.LocalEdge s := ⟨v, hv⟩
  have heq : (D.certificate.tamedSystem.arc e).ends = v.ends :=
    congrArg MarkedSphere.Vertex.ends (D.tamedRepresentative_class e)
  apply hp
  apply D.certificate.tamedSystem.endpoints_mem e
  rw [heq, hve]
  simp

end TamedFaceData

/-- Under only the existing CurveComplexClassical inputs, every maximal face has a PL
representative system with saturated cofacial endpoint pairs. -/
theorem maximal_has_saturated_regions
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (s : Finset MarkedSphere.Vertex) (hs : MaximalFace s) :
    ∃ D : TamedFaceData s, ∀ f p q, p ≠ q →
      mark p ∈ closure (D.certificate.complement.face f) →
      mark q ∈ closure (D.certificate.complement.face f) →
      ∃ v ∈ s, v.ends = {p, q} := by
  have ha : s ∈ A.faces := by
    have hX := hs.1
    rw [← stage_zero_eq_X c1 c5g c5c
      (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)] at hX
    exact hX.1
  obtain ⟨D⟩ := tamedFaceData_exists c1 c1r c3 s ha
  exact ⟨D, D.maximal_cofacial_pair_present c2b hs⟩

end Topo.MaximalArcRegionSaturation
