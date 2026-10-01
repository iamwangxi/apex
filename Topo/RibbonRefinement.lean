import Topo.RibbonTransport

/-! Canonical refinement of actual complement components under deletion.
It is independent of the labels chosen by separate C3 calls. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

namespace Components
variable {S T U : Set Space}

def point (C : Components S) : Space := Classical.choose C.2

theorem point_mem_source (C : Components S) : C.point ∈ S :=
  (Classical.choose_spec C.2).1

theorem component_point (C : Components S) : connectedComponentIn S C.point = C.1 :=
  (Classical.choose_spec C.2).2

theorem point_mem (C : Components S) : C.point ∈ C.1 := by
  rw [← C.component_point]
  exact mem_connectedComponentIn C.point_mem_source

def refine (h : S ⊆ T) (C : Components S) : Components T :=
  ⟨connectedComponentIn T C.point, C.point, h C.point_mem_source, rfl⟩

theorem subset_refine (h : S ⊆ T) (C : Components S) : C.1 ⊆ (refine h C).1 := by
  rw [← C.component_point]
  exact connectedComponentIn_mono C.point h

theorem refine_at (h : S ⊆ T) (C : Components S) {x : Space} (hx : x ∈ C.1) :
    connectedComponentIn T x = (refine h C).1 :=
  (connectedComponentIn_eq (subset_refine h C hx)).symm

theorem refine_self (C : Components S) : refine (Set.Subset.refl S) C = C := by
  apply Subtype.ext
  exact C.component_point

theorem refine_comp (h : S ⊆ T) (k : T ⊆ U) (C : Components S) :
    refine k (refine h C) = refine (h.trans k) C := by
  apply Subtype.ext
  exact (refine_at k (refine h C) (subset_refine h C C.point_mem)).symm

theorem refine_marks (h : S ⊆ T) (C : Components S) (v : Mark)
    (hv : mark v ∈ C.1) : mark v ∈ (refine h C).1 := subset_refine h C hv

end Components

variable {E : Type} [Fintype E]

def deletionRefinement (G : ArcSystem E) {Q R : Finset E} (h : Q ⊆ R) :
    Components (retainedGraph G R)ᶜ → Components (retainedGraph G Q)ᶜ :=
  Components.refine (Set.compl_subset_compl.mpr (retainedGraph_mono G h))

theorem deletionRefinement_subset (G : ArcSystem E) {Q R : Finset E} (h : Q ⊆ R)
    (C : Components (retainedGraph G R)ᶜ) : C.1 ⊆ (deletionRefinement G h C).1 :=
  Components.subset_refine _ C

theorem deletionRefinement_comp (G : ArcSystem E) {Q R S : Finset E}
    (h : Q ⊆ R) (k : R ⊆ S) (C : Components (retainedGraph G S)ᶜ) :
    deletionRefinement G h (deletionRefinement G k C) =
      deletionRefinement G (h.trans k) C := Components.refine_comp _ _ C

/-- Every separate C3 partition labels the same intrinsic larger component.
This proves compatibility of actual C3 dictionaries, not the still-missing
compatibility with the fixed finite atom-region deletion. -/
theorem deletionRefinement_unique (G : ArcSystem E) {Q R : Finset E} (h : Q ⊆ R)
    (C : Components (retainedGraph G R)ᶜ) {D : Components (retainedGraph G Q)ᶜ}
    (hCD : C.1 ⊆ D.1) : deletionRefinement G h C = D := by
  obtain ⟨x, hx, hD⟩ := D.2
  have hp : C.point ∈ connectedComponentIn (retainedGraph G Q)ᶜ x :=
    hD.symm ▸ hCD C.point_mem
  apply Subtype.ext
  exact (connectedComponentIn_eq hp).symm.trans hD

end Topo.RealRibbon
