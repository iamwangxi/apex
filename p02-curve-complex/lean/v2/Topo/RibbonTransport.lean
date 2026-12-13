import Topo.RibbonCertificate
import Topo.RibbonExtremeRegions

/-! Uniform transport of the fixed atom partition to the original sphere.
The every-Q component equivalence is proved here for subsingleton edge types. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

theorem usedMarks_map (G : ArcSystem E) (h : FixedHomeomorph) (Q : Finset E) :
    usedMarks (G.map h) Q = usedMarks G Q := by
  unfold usedMarks
  congr 1
  funext e
  exact Arc.map_ends _ _

theorem retainedGraph_map (G : ArcSystem E) (h : FixedHomeomorph) (Q : Finset E) :
    retainedGraph (G.map h) Q = h.1 '' retainedGraph G Q := by
  rw [retainedGraph, usedMarks_map]
  ext x
  constructor
  · rintro (hx | ⟨v, hv, rfl⟩)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨heQ, y, hy, rfl⟩ := Set.mem_iUnion.mp he
      exact ⟨y, Or.inl (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heQ, hy⟩⟩), rfl⟩
    · exact ⟨mark v, Or.inr ⟨v, hv, rfl⟩, h.2 v⟩
  · rintro ⟨y, (hx | ⟨v, hv, rfl⟩), rfl⟩
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨heQ, hy⟩ := Set.mem_iUnion.mp he
      exact Or.inl (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨heQ, ⟨y, hy, rfl⟩⟩⟩)
    · exact Or.inr ⟨v, hv, (h.2 v).symm⟩

namespace Certificate
variable {G : ArcSystem E} (C : Certificate G)

theorem model_structure :
    (∀ d, C.model.origin (C.model.rotation d) = C.model.origin d) ∧
    (∀ d d', C.model.origin d = C.model.origin d' →
      ∃ n < Fintype.card (Budget.Dart E), (C.model.rotation ^ n) d = d') ∧
    (∀ d, C.model.side (C.model.facePerm d) = C.model.side d) ∧
    (∀ f, Fintype.card E = 0 ∨ ∃ d, C.model.side d = f) ∧
    Budget.Connected C.model.adj Finset.univ ∧
    ((C.model.used Finset.univ).card +
      (∑ f, (2 - (C.model.boundaryCount f : ℤ))) = (Fintype.card E : ℤ) + 2) := by
  have hdec : (fun a b : Fin C.faceCount ↦ Classical.propDecidable (a = b)) =
      instDecidableEqFin C.faceCount := Subsingleton.elim _ _
  have hs := C.complement.ribbon_structure C.tamed_tight
  rw [hdec] at hs
  exact hs

theorem tamed_retained_graph (Q : Finset E) :
    retainedGraph C.tamedSystem Q = C.motion.slice 1 '' retainedGraph G Q := by
  exact retainedGraph_map (tight G) (isotopySlice C.motion 1) Q

def realize (r : Finset (Budget.Atom E (Fin C.faceCount))) : Set Space :=
  C.motion.slice 1 ⁻¹' C.complement.realize r

theorem active_carriers_cover (Q : Finset E) :
    (⋃ a ∈ (C.model.active Q : Set (Budget.Atom E (Fin C.faceCount))),
      C.motion.slice 1 ⁻¹' C.complement.atomCarrier a) = (retainedGraph G Q)ᶜ := by
  rw [← Set.preimage_iUnion₂]
  change C.motion.slice 1 ⁻¹'
    (⋃ a ∈ (C.complement.ribbon.active Q : Set (Budget.Atom E (Fin C.faceCount))),
      C.complement.atomCarrier a) = _
  have hc := C.complement.active_carriers_cover C.tamed_tight Q
  rw [hc, Set.preimage_compl, C.tamed_retained_graph Q]
  simp

theorem realize_marks (r : Finset (Budget.Atom E (Fin C.faceCount))) (v : Mark) :
    mark v ∈ C.realize r ↔ v ∈ Budget.Map.inside r := by
  change C.motion.slice 1 (mark v) ∈ C.complement.realize r ↔ _
  rw [C.motion.fixed 1 _ ⟨v, rfl⟩]
  simpa only [Budget.Map.inside, Finset.mem_filter, Finset.mem_univ, true_and] using
    C.complement.realize_marks r v

theorem realize_subset_complement {Q : Finset E}
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.complement.ribbon.IsRegion Q r) :
    C.realize r ⊆ (retainedGraph G Q)ᶜ := by
  have hs := Set.preimage_mono (f := C.motion.slice 1)
    (C.complement.realize_subset_complement C.tamed_tight hr)
  rw [Set.preimage_compl, C.tamed_retained_graph Q] at hs
  simpa only [realize, (C.motion.slice 1).injective.preimage_image] using hs

def sideCurve (d : E × Bool) (t : unitInterval) : Space :=
  (C.motion.slice 1).symm
    (ClassicalInputs.sideCurve C.neighborhood C.complement.sideChoice d t)

theorem sideCurve_mem_realize (r : Finset (Budget.Atom E (Fin C.faceCount)))
    (d : E × Bool) (t : unitInterval) :
    C.sideCurve d t ∈ C.realize r ↔ Budget.Atom.face (C.model.side d) ∈ r := by
  change C.motion.slice 1 ((C.motion.slice 1).symm _) ∈ C.complement.realize r ↔ _
  rw [Homeomorph.apply_symm_apply]
  exact C.complement.sideCurve_mem_realize r d t

theorem realize_boundary (Q : Finset E) (r : Finset (Budget.Atom E (Fin C.faceCount)))
    (e : E) : e ∈ C.model.boundary Q r ↔ e ∈ Q ∧
      (Set.range (C.sideCurve (e, false)) ⊆ C.realize r ∨
       Set.range (C.sideCurve (e, true)) ⊆ C.realize r) := by
  have hs (d : E × Bool) : Set.range (C.sideCurve d) ⊆ C.realize r ↔
      Budget.Atom.face (C.model.side d) ∈ r := by
    constructor
    · intro h
      exact (C.sideCurve_mem_realize r d 0).mp (h ⟨0, rfl⟩)
    · rintro h x ⟨t, rfl⟩
      exact (C.sideCurve_mem_realize r d t).mpr h
  simp only [Budget.Map.boundary, Finset.mem_filter, hs]

theorem fullDictionary_realize (r : C.complement.Regions Finset.univ) :
    (C.fullDictionary r).1 = C.realize r.1 := by
  obtain ⟨f, hf⟩ := C.complement.fullRegionEquiv.surjective r
  subst r
  rw [C.fullDictionary_face]
  exact congrArg (Set.preimage (C.motion.slice 1))
    (C.complement.realize_faceAtoms C.tamed_tight f).symm

def emptyDictionary : C.complement.Regions ∅ ≃ Components (retainedGraph G ∅)ᶜ :=
  (C.complement.emptyDictionary C.tamed_tight).trans
    (componentsCongr (show (retainedGraph C.tamedSystem ∅)ᶜ = (retainedGraph G ∅)ᶜ by simp))

theorem emptyDictionary_realize (r : C.complement.Regions ∅) :
    (C.emptyDictionary r).1 = C.realize r.1 := by
  rw [emptyDictionary, Equiv.trans_apply, componentsCongr_set,
    C.complement.emptyDictionary_realize]
  have hr := (C.complement.empty_region_iff C.tamed_tight r.1).mp r.2
  have hc := C.complement.active_carriers_cover C.tamed_tight ∅
  simp only [C.complement.active_empty, retainedGraph_empty, Set.compl_empty] at hc
  change C.complement.realize r.1 = C.motion.slice 1 ⁻¹' C.complement.realize r.1
  rw [hr]
  change (⋃ a ∈ (↑(Finset.univ : Finset (Budget.Atom E (Fin C.faceCount))) : Set _),
    C.complement.atomCarrier a) = C.motion.slice 1 ⁻¹'
      (⋃ a ∈ (↑(Finset.univ : Finset (Budget.Atom E (Fin C.faceCount))) : Set _),
        C.complement.atomCarrier a)
  rw [hc]
  simp

theorem dictionary_all_subsingleton [Subsingleton E] (Q : Finset E) :
    ∃ D : C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
      ∀ r, (D r).1 = C.realize r.1 := by
  by_cases hQ : Q = ∅
  · subst Q
    exact ⟨C.emptyDictionary, C.emptyDictionary_realize⟩
  · have hU : Q = Finset.univ := by
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
      apply Finset.eq_univ_of_forall
      intro j
      exact Subsingleton.elim e j ▸ he
    subst Q
    exact ⟨C.fullDictionary, C.fullDictionary_realize⟩

end Certificate

theorem face_certificate (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (s : Finset MarkedSphere.Vertex)
    (hs : MarkedSphere.IsFace s) :
    ∃ G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s}, Nonempty (Certificate G) ∧
      (∀ e, ArcClass.mk (G.arc e) = e.1.1) ∧ ∀ e, Essential (G.arc e).1 := by
  obtain ⟨G, hclass, hess⟩ := face_arcSystem s hs
  exact ⟨G, certificate_exists c1 c1r c3 G, hclass, hess⟩

end Topo.RealRibbon
