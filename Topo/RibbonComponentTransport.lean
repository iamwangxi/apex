import Topo.RibbonEdgeIncidence

/-! The conditional local dictionary is transported through SphereRibbonBridge's single
ambient isotopy back to the original sphere and its retained graph. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

theorem complement_preimage (Q : Finset E) :
    C.motion.slice 1 ⁻¹' (retainedGraph C.tamedSystem Q)ᶜ = (retainedGraph G Q)ᶜ := by
  rw [Set.preimage_compl, C.tamed_retained_graph]
  simp

def dictionaryOfLocal (L : C.complement.ComponentLocalObligations) (Q : Finset E) :
    C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ :=
  ((C.complement.componentPartition C.tamed_tight L Q).preimage
      (C.motion.slice 1)).dictionary.trans (componentsCongr (C.complement_preimage Q))

@[simp] theorem dictionaryOfLocal_realize
    (L : C.complement.ComponentLocalObligations) (Q : Finset E)
    (r : C.complement.Regions Q) :
    (C.dictionaryOfLocal L Q r).1 = C.realize r.1 := by
  have he := componentsCongr_set (C.complement_preimage Q)
    (show Components (C.motion.slice 1 ⁻¹' (retainedGraph C.tamedSystem Q)ᶜ) from
      ((C.complement.componentPartition C.tamed_tight L Q).preimage
        (C.motion.slice 1)).dictionary r)
  refine he.trans ?_
  change FinitePartition.support
    (fun a ↦ C.motion.slice 1 ⁻¹' C.complement.atomCarrier a) r.1 = C.realize r.1
  simp only [FinitePartition.support, ← Set.preimage_iUnion₂]
  rfl

theorem dictionary_all_of_local (L : C.complement.ComponentLocalObligations) :
    ∀ Q : Finset E, ∃ D : C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ,
      ∀ r, (D r).1 = C.realize r.1 :=
  fun Q ↦ ⟨C.dictionaryOfLocal L Q, C.dictionaryOfLocal_realize L Q⟩

theorem region_support_connected {Q : Finset E}
    {r : Finset (Budget.Atom E (Fin C.faceCount))} (hr : C.complement.ribbon.IsRegion Q r) :
    IsConnected (C.realize r) :=
  (C.motion.slice 1).isConnected_preimage.mpr
    (C.complement.region_support_connected C.tamed_tight hr)

/-- Without the last incidence obligation, every fixed RibbonBudget region already
maps into a well-defined actual component. Equality of supports remains
the additional content of the conditional dictionary. -/
def regionComponent (Q : Finset E) (r : C.complement.Regions Q) :
    Components (retainedGraph G Q)ᶜ :=
  let hc := C.region_support_connected r.2
  let x := Classical.choose hc.nonempty
  let hx := Classical.choose_spec hc.nonempty
  ⟨connectedComponentIn (retainedGraph G Q)ᶜ x, x,
    C.realize_subset_complement r.2 hx, rfl⟩

theorem realize_subset_regionComponent (Q : Finset E) (r : C.complement.Regions Q) :
    C.realize r.1 ⊆ (C.regionComponent Q r).1 :=
  (C.region_support_connected r.2).isPreconnected.subset_connectedComponentIn
    (Classical.choose_spec (C.region_support_connected r.2).nonempty)
    (C.realize_subset_complement r.2)

theorem regionComponent_at (Q : Finset E) (r : C.complement.Regions Q)
    {x : Space} (hx : x ∈ C.realize r.1) :
    connectedComponentIn (retainedGraph G Q)ᶜ x = (C.regionComponent Q r).1 :=
  (connectedComponentIn_eq (C.realize_subset_regionComponent Q r hx)).symm

/-- Every real component contains a fixed-model region, so this map is
surjective. Injectivity is precisely the unresolved maximality issue. -/
theorem regionComponent_surjective (Q : Finset E) :
    Function.Surjective (C.regionComponent Q) := by
  rintro ⟨D, x, hx, hD⟩
  have hcover := C.active_carriers_cover Q
  rw [← hcover] at hx
  obtain ⟨a, ha, hxa⟩ := FinitePartition.mem_support.mp hx
  obtain ⟨r, hr, har⟩ := Budget.exists_region C.model.adj C.model.adj_symm
    (C.model.active Q) ha
  let R : C.complement.Regions Q := ⟨r, hr⟩
  have hxR : x ∈ C.realize r := by
    change C.motion.slice 1 x ∈ C.complement.realize r
    exact FinitePartition.mem_support.mpr ⟨a, har, hxa⟩
  exact ⟨R, Subtype.ext ((C.regionComponent_at Q R hxR).symm.trans hD)⟩

def dictionaryOfIncidence (H : C.complement.EdgeFaceIncidence) (Q : Finset E) :
    C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ :=
  C.dictionaryOfLocal (C.complement.localObligationsOfIncidence C.tamed_tight H) Q

@[simp] theorem dictionaryOfIncidence_realize (H : C.complement.EdgeFaceIncidence)
    (Q : Finset E) (r : C.complement.Regions Q) :
    (C.dictionaryOfIncidence H Q r).1 = C.realize r.1 :=
  C.dictionaryOfLocal_realize _ Q r

def dictionaryOfRetainedDiskIncidence
    (H : C.complement.RetainedDiskEdgeFaceIncidence) (Q : Finset E) :
    C.complement.Regions Q ≃ Components (retainedGraph G Q)ᶜ :=
  C.dictionaryOfLocal
    (C.complement.localObligationsOfRetainedDiskIncidence C.tamed_tight H) Q

@[simp] theorem dictionaryOfRetainedDiskIncidence_realize
    (H : C.complement.RetainedDiskEdgeFaceIncidence) (Q : Finset E)
    (r : C.complement.Regions Q) :
    (C.dictionaryOfRetainedDiskIncidence H Q r).1 = C.realize r.1 :=
  C.dictionaryOfLocal_realize _ Q r

end Topo.RealRibbon.Certificate
