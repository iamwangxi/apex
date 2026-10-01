import Topo.RibbonDiskEdgeIncidence

/-! The fixed full-graph ribbon dictionary for every retained subsystem,
under the explicit, unlabelled C1e local-flatness supplement. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

/-- No incidence or local-openness proof is an additional argument here. -/
def dictionaryOfLocalFlatness (H : C.tamedSystem.OpenEdgeLocalFlatness) (Q : Finset E) :
    C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ :=
  C.dictionaryOfIncidence (C.complement.edgeFaceIncidence_of_local_flatness H) Q

@[simp] theorem dictionaryOfLocalFlatness_realize
    (H : C.tamedSystem.OpenEdgeLocalFlatness) (Q : Finset E)
    (r : C.complement.Regions Q) :
    (C.dictionaryOfLocalFlatness H Q r).1 = C.realize r.1 :=
  C.dictionaryOfIncidence_realize _ Q r

/-- One certificate, one fixed model, all Q, with supports equal to the
actual complementary components on the original sphere. -/
theorem dictionary_all_of_local_flatness (H : C.tamedSystem.OpenEdgeLocalFlatness) :
    ∀ Q : Finset E, ∃ D : C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
      ∀ r, (D r).1 = C.realize r.1 :=
  fun Q ↦ ⟨C.dictionaryOfLocalFlatness H Q, C.dictionaryOfLocalFlatness_realize H Q⟩

theorem component_eq_realize_of_local_flatness
    (H : C.tamedSystem.OpenEdgeLocalFlatness) (Q : Finset E)
    (r : C.complement.Regions Q) {x : Space} (hx : x ∈ C.realize r.1) :
    connectedComponentIn (retainedGraph G Q)ᶜ x = C.realize r.1 := by
  have hs := C.dictionaryOfLocalFlatness_realize H Q r
  obtain ⟨y, hy, hD⟩ := (C.dictionaryOfLocalFlatness H Q r).2
  have hxD : x ∈ (C.dictionaryOfLocalFlatness H Q r).1 := hs.symm ▸ hx
  rw [← hD] at hxD
  exact (connectedComponentIn_eq hxD).symm.trans (hD.trans hs)

end Topo.RealRibbon.Certificate

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

/-- The old certificate does not store PL evidence. Keep that evidence in
the existential instead of trying to recover it from an arbitrary certificate.
This uses exactly the three pre-existing classical parameters. -/
theorem certificate_with_PL_exists
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (G : ArcSystem E) :
    ∃ C : Certificate G, ∀ e, OctahedralPL (C.tamedSystem.arc e).1 := by
  obtain ⟨H, hH⟩ := c1 E (tight G)
  obtain ⟨N, _⟩ := c1r E ((tight G).map (isotopySlice H 1)) hH
    Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨n, P⟩ := c3 E _ N
  let C : Certificate G := ⟨H, N, n, Classical.choice P⟩
  exact ⟨C, hH⟩

/-- The complete existence statement records all four classical parameters.
The same full-system certificate works simultaneously for every Q. C1e is
applied only with the PL evidence retained in the preceding theorem. -/
theorem fixed_model_dictionary_exists
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (G : ArcSystem E) :
    ∃ C : Certificate G,
      ∀ Q : Finset E, ∃ D : C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
        ∀ r, (D r).1 = C.realize r.1 := by
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 G
  exact ⟨C, C.dictionary_all_of_local_flatness (c1e E C.tamedSystem hPL)⟩

end Topo.RealRibbon
