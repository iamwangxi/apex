import Topo.RibbonLegalGeometry
import Topo.LoopRectangle

/-! Full Legal reduction. The single outstanding geometric construction is
exposed explicitly as LoopFillings; it is not a new classical theorem. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

/-- Outstanding construction obligation, only for the MIXED regions tested
by RibbonBudget. Existence of these rectangles is deliberately not claimed here. -/
def LoopFillings : Prop :=
  ∀ e f, e ≠ f → C.model.Loop e → C.model.ends e = C.model.ends f →
    ∀ r, C.model.IsRegion {e, f} r → C.model.boundary {e, f} r = {e, f} →
      Budget.Map.k r = 0 →
        Nonempty (LoopRectangle (G.arc e).1 (G.arc f).1 (C.realize r))

/-- Once the remaining pinched-rectangle construction is supplied, the
revised C4l and the actual distinct face classes finish all of RibbonBudget Legal. -/
theorem model_legal_of_loopFillings
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hess : ∀ e, MarkedSphere.Essential (G.arc e).1)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e)))
    (hfill : C.LoopFillings) : C.model.Legal := by
  refine ⟨C.model_essential c2a H hess, ?_⟩
  intro e f hef hends r hr hb
  by_cases he : C.model.Loop e
  · by_contra hk
    have hk0 : Budget.Map.k r = 0 := by omega
    obtain ⟨W⟩ := hfill e f hef he hends r hr hb hk0
    have hmarks := C.empty_loop_pair_closure_marks H hr hb hk0 W.left hends
    have hi := W.isotopic c4l hmarks
    exact hef (hinj ((ArcClass.mk_eq_iff _ _).mpr hi))
  · exact C.nonloop_pair_positive c2a c4i H hinj hef hends he hr

/-- A complete Legal theorem for systems having at most one loop of each
basepoint. This restriction does not cover all faces of A. -/
theorem model_legal_of_no_same_base_loops
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (H : C.tamedSystem.OpenEdgeLocalFlatness)
    (hess : ∀ e, MarkedSphere.Essential (G.arc e).1)
    (hinj : Function.Injective (fun e ↦ ArcClass.mk (G.arc e)))
    (hunique : ∀ e f, C.model.Loop e → C.model.ends e = C.model.ends f → e = f) :
    C.model.Legal := by
  refine ⟨C.model_essential c2a H hess, ?_⟩
  intro e f hef hends r hr _hb
  have he : ¬ C.model.Loop e := fun he ↦ hef (hunique e f he hends)
  exact C.nonloop_pair_positive c2a c4i H hinj hef hends he hr

end Topo.RealRibbon.Certificate

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

set_option maxHeartbeats 1000000 in
-- Transport of decidable equality on the concrete nested face subtype costs extra elaboration.
/-- Arbitrary non-loop faces, and faces with distinct loop basepoints, now
have the full Legal property for one fixed SphereRibbonBridge model. -/
theorem face_legal_of_no_same_base_loops
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (s : Finset MarkedSphere.Vertex) (hs : MarkedSphere.IsFace s)
    (hunique : ∀ v ∈ s, ∀ w ∈ s, v.Loop → v.ends = w.ends → v = w) :
    ∃ G : ArcSystem {v : MarkedSphere.Vertex // v ∈ s},
      ∃ C : Certificate G, (∀ e, ArcClass.mk (G.arc e) = e.1.1) ∧ C.model.Legal := by
  obtain ⟨G, hclass, hess⟩ := face_arcSystem s hs
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  have H := c1e _ C.tamedSystem hPL
  have hu : ∀ e f, C.model.Loop e → C.model.ends e = C.model.ends f → e = f := by
    intro e f he hef
    have hel : e.1.Loop := by
      change e.1.1.Loop
      rw [← hclass e]
      exact (C.legal_model_loop_iff e).mp he
    have hend : e.1.ends = f.1.ends := by
      change e.1.1.ends = f.1.1.ends
      rw [← hclass e, ← hclass f]
      simpa only [ArcClass.mk_ends, C.model_ends] using hef
    exact Subtype.ext (hunique e.1 e.2 f.1 f.2 hel hend)
  refine ⟨G, C, hclass, ?_⟩
  convert C.model_legal_of_no_same_base_loops c2a c4i H hess
    (face_arcSystem_injective hclass) hu using 1

end Topo.RealRibbon
