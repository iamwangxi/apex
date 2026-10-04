import Topo.LoopMixedSelection

/-! General RibbonBudget Legal on actual face representatives, with the corrected
C4l zero/nonzero split and no outstanding loop-filling assumption. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

set_option maxHeartbeats 2000000 in
-- The auxiliary retained-pair certificate has a dependent finite edge subtype.
theorem loopPairPositive
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c1e : OpenEdgeLocalFlatnessTheorem) (c2a : JordanSchoenflies)
    (c4l : BasedLoopIsotopySplit) (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hess : ∀ e, MarkedSphere.Essential (G.arc e).1)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e)))
    {e f : E} (hef : e ≠ f) (he : C.model.Loop e) (hends : C.model.ends e = C.model.ends f)
    {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r) (hb : C.model.boundary {e, f} r = {e, f}) :
    0 < Budget.Map.k r := by
  by_contra hk
  have hk0 : Budget.Map.k r = 0 := by omega
  have hl : (G.arc e).Loop := (C.legal_model_loop_iff e).mp he
  have hend : (G.arc e).ends = (G.arc f).ends := by simpa only [C.model_ends] using hends
  obtain ⟨a⟩ := (G.arc e).loop_iff_circle.mp hl
  have heends : (G.arc e).ends = {a.base} := a.endpoints
  have hfends : (G.arc f).ends = {a.base} := hend.symm.trans heends
  obtain ⟨D, hPL, j, hface, hcount, _hDisk, hEmpty⟩ :=
    C.legal_empty_pair_piece c1 c1r c3 c2a H hend hr hk0
  let ee : {q : E // q ∈ ({e, f} : Finset E)} := ⟨e, by simp⟩
  let ff : {q : E // q ∈ ({e, f} : Finset E)} := ⟨f, by simp⟩
  have hee : ee ≠ ff := fun h ↦ hef (congrArg Subtype.val h)
  have hused : usedMarks (restrict G {e, f}) Finset.univ = usedMarks G {e, f} := by
    ext p
    simp [usedMarks, restrict]
  have hV : D.tamedSystem.vertices = {a.base} := by
    change usedMarks (restrict G {e, f}) Finset.univ = {a.base}
    rw [hused]
    simp [usedMarks, heends, hfends]
  letI : Subsingleton D.tamedSystem.Vertex := ⟨by
    intro x y
    apply Subtype.ext
    have hx : x.1 = a.base := by
      have h := x.2
      simpa only [hV, Finset.mem_singleton] using h
    have hy : y.1 = a.base := by
      have h := y.2
      simpa only [hV, Finset.mem_singleton] using h
    exact hx.trans hy.symm⟩
  have hVcard : D.tamedSystem.vertices.card = 1 := by simp [hV]
  have hE : Fintype.card {q : E // q ∈ ({e, f} : Finset E)} = 2 := by
    rw [Fintype.card_coe, Finset.card_pair hef]
  have hret : retainedGraph (restrict G {e, f}) Finset.univ = retainedGraph G {e, f} := by
    ext x
    simp [retainedGraph, restrict, usedMarks]
  have hconn : IsConnected D.tamedSystem.graph := by
    rw [D.tamed_graph, hret]
    exact (legal_same_ends_pair_connected G e f hend).image _
      (D.motion.slice 1).continuous.continuousOn
  have hPi : D.motion.slice 1 '' D.face j = D.complement.face j := by
    change D.motion.slice 1 '' (D.motion.slice 1 ⁻¹' D.complement.face j) = _
    exact Set.image_preimage_eq _ (D.motion.slice 1).surjective
  have hfront : frontier (D.complement.face j) =
      (D.tamedSystem.arc ee).1 ∪ (D.tamedSystem.arc ff).1 := by
    rw [← hPi, ← (D.motion.slice 1).image_frontier, hface,
      C.pair_region_frontier H hr hb, Set.image_union]
    rfl
  have hIso (q : {q : E // q ∈ ({e, f} : Finset E)}) :
      AmbientIsotopic marks (G.arc q.1).1 (D.tamedSystem.arc q).1 := ⟨D.motion, rfl⟩
  have hEss : MarkedSphere.Essential (D.tamedSystem.arc ee).1 :=
    (isotopic_essential (hIso ee)).mp (hess e)
  have hSame := D.complement.empty_pair_face_isotopic (D.neighborhood.tail ee)
    c2a c4l D.tamed_tight hVcard hE hconn (c1e _ D.tamedSystem hPL)
    j ee ff hee hfront hEmpty hEss
  have hOriginal : AmbientIsotopic marks (G.arc e).1 (G.arc f).1 :=
    (hIso ee).trans (hSame.trans (hIso ff).symm)
  exact hef (hinj ((ArcClass.mk_eq_iff _ _).mpr hOriginal))

theorem realModelLegal
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c1e : OpenEdgeLocalFlatnessTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopySplit)
    (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hess : ∀ e, MarkedSphere.Essential (G.arc e).1)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e))) : C.model.Legal := by
  refine ⟨C.model_essential c2a H hess, ?_⟩
  intro e f hef hends r hr hb
  by_cases he : C.model.Loop e
  · exact C.loopPairPositive c1 c1r c3 c1e c2a c4l H hess hinj hef he hends hr hb
  · exact C.nonloop_pair_positive c2a c4i H hinj hef hends he hr

end Topo.RealRibbon.Certificate

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

set_option maxHeartbeats 2000000 in
-- Concrete face-subtype decidable equality must be transported to the fixed generic model.
theorem realFaceLegal
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (c1e : OpenEdgeLocalFlatnessTheorem) (c2a : JordanSchoenflies)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopySplit)
    (s : Finset MarkedSphere.Vertex) (hs : MarkedSphere.IsFace s) :
    ∃ G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s},
      ∃ C : Certificate G, (∀ e, ArcClass.mk (G.arc e) = e.1.1) ∧ C.model.Legal ∧
        ∀ Q : Finset {v : MarkedSphere.Vertex // v ∈ s},
          ∃ D : C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
            ∀ r, (D r).1 = C.realize r.1 := by
  obtain ⟨G, hclass, hess⟩ := face_arcSystem s hs
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  have H := c1e _ C.tamedSystem hPL
  refine ⟨G, C, hclass, ?_, C.dictionary_all_of_local_flatness H⟩
  convert C.realModelLegal c1 c1r c3 c1e c2a c4i c4l H hess
    (face_arcSystem_injective hclass) using 1

end Topo.RealRibbon
