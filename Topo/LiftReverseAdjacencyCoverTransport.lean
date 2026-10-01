import Topo.LiftReverseAdjacencyMarkedTransport

/-! One MC replacement transports an entire ordered curve pair.  Equality
of carriers is required only before MC; afterward their isotopy classes are
preserved by one and the same upstairs ambient motion. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open SurfaceCurves GenusTwoCoverInputs MarkedSphere

theorem full_preimage_image (C : Cover) (F : GenusTwo.Space ≃ₜ GenusTwo.Space)
    (g : MarkingHomeomorph) (hg : ∀ x, C.p (F x) = g.homeo (C.p x))
    (Z : Set MarkedSphere.Space) :
    F '' (C.p ⁻¹' Z) = C.p ⁻¹' (g.homeo '' Z) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨C.p y, hy, (hg y).symm⟩
  · rintro ⟨z, hz, he⟩
    refine ⟨F.symm x, ?_, by simp⟩
    have hh : g.homeo (C.p (F.symm x)) = g.homeo z := by
      rw [← hg, Homeomorph.apply_symm_apply, he]
    change C.p (F.symm x) ∈ Z
    rw [g.homeo.injective hh]
    exact hz

/-- The crucial simultaneous statement.  CC is not used, and MC is used
ONCE.  The two class equations refer to the same F and the same motion H. -/
theorem joint_symmetric_transport (C : Cover) (hMC : SymmetricMappingClasses)
    (c d e f : GenusTwo.Curve) (h : GenusTwo.Space ≃ₜ GenusTwo.Space)
    (hc : h '' c.1 = e.1) (hd : h '' d.1 = f.1) :
    ∃ F : GenusTwo.Space ≃ₜ GenusTwo.Space, FiberPreserving C F ∧
      classOf (c.mapHomeomorph F) = classOf e ∧
      classOf (d.mapHomeomorph F) = classOf f := by
  obtain ⟨H, hH⟩ := hMC C h
  refine ⟨h.trans (H.slice 1), hH, ?_, ?_⟩
  · apply (SurfaceCurves.classOf_eq_iff _ _).mpr
    apply Isotopic.symm
    refine ⟨H, ?_⟩
    change H.slice 1 '' e.1 = (fun x ↦ H.slice 1 (h x)) '' c.1
    rw [← hc]
    exact Set.image_image _ _ _
  · apply (SurfaceCurves.classOf_eq_iff _ _).mpr
    apply Isotopic.symm
    refine ⟨H, ?_⟩
    change H.slice 1 '' f.1 = (fun x ↦ H.slice 1 (h x)) '' d.1
    rw [← hd]
    exact Set.image_image _ _ _

/-- A nonseparating full-preimage curve proves the downstairs carrier
nonseparating, hence essential.  This avoids adding a Jordan input merely to
type the standard arcs as vertices. -/
theorem essential_of_nonseparating_preimage (C : Cover) (a : Arc)
    (c : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hn : ¬ Separates c.1) :
    MarkedSphere.Essential a.1 := by
  apply essential_of_nonseparating
  have hn' : IsPreconnected c.1ᶜ := by simpa only [Separates, not_not] using hn
  have he : C.p '' c.1ᶜ = a.1ᶜ := by
    rw [hc, ← Set.preimage_compl, Set.image_preimage_eq _ C.surjective]
  rw [← he]
  exact hn'.image C.p C.p.continuous.continuousOn

/-- Outputs to be supplied by BranchedArcLift/BranchedArcDictionary, not additional classical inputs.
Only actual non-loop full-preimage curve objects and nonseparation occur. -/
def NonloopLiftObjects (C : Cover) : Prop :=
  ∀ a : Arc, ¬ a.Loop → ∃ c : GenusTwo.Curve,
    c.1 = C.p ⁻¹' a.1 ∧ ¬ Separates c.1

/-- The dictionary's injectivity alone, phrased in LiftForwardAdjacency's graph relation.
This interface contains no intersection or adjacency assertion. -/
def LiftClassInjective (C : Cover) : Prop :=
  ∀ v w : GenusTwoSphere.Vertex, ∀ u : GenusTwo.Vertex,
    LiftForwardAdjacency.LiftRelation C v.1.1 u → LiftForwardAdjacency.LiftRelation C w.1.1 u → v = w

end Topo.LiftReverseAdjacency
