import Topo.GenusTwoSphereClassical
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Connected.Clopen

/-! Elementary consequences of the EXISTING cover charts. No preimage
classification or monodromy conclusion is added as an assumption. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs

private theorem open_image_patch {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : X → Y) {U : Set X} {V : Set Y} (_hU : IsOpen U) (hV : IsOpen V)
    (hm : MapsTo p U V) (hp : IsOpenMap hm.restrict)
    {S : Set X} (hS : IsOpen S) : IsOpen (p '' (U ∩ S)) := by
  have hi := hp (Subtype.val ⁻¹' S) (hS.preimage continuous_subtype_val)
  have ho := hV.isOpenMap_subtype_val _ hi
  convert ho using 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxU, hxS⟩, rfl⟩
    exact ⟨⟨p x, hm hxU⟩, ⟨⟨x, hxU⟩, hxS, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨x.1, ⟨x.2, hx⟩, congrArg Subtype.val hxy⟩

theorem BranchChart.isOpenMap_restrict {C : Cover} {w : GenusTwo.Space} {b : Sphere}
    (A : BranchChart C.p w b) : IsOpenMap A.maps.restrict := by
  have he : A.maps.restrict = A.target.symm ∘ (fun z : ℂ ↦ z ^ 2) ∘ A.source := by
    funext y
    apply A.target.injective
    change A.target ⟨C.p y.1, A.maps y.2⟩ =
      A.target (A.target.symm ((A.source y) ^ 2))
    rw [Homeomorph.apply_symm_apply]
    exact A.square y
  rw [he]
  exact A.target.symm.isOpenMap.comp
    ((Complex.isOpenQuotientMap_pow 2).isOpenMap.comp A.source.isOpenMap)

theorem TwoSheetChart.isOpenMap_restrict {C : Cover} {x : Sphere}
    (A : TwoSheetChart C.p x) :
    IsOpenMap (A.region.restrictPreimage C.p) := by
  have he : A.region.restrictPreimage C.p = Prod.fst ∘ A.chart := by
    funext y
    exact Subtype.ext (A.projection_eq y).symm
  rw [he]
  exact isOpenMap_fst.comp A.chart.isOpenMap

/-- Openness follows locally from the two-sheet chart and z ↦ z². -/
theorem Cover.isOpenMap (C : Cover) : IsOpenMap C.p := by
  intro S hS
  apply isOpen_iff_forall_mem_open.mpr
  rintro y ⟨w, hwS, rfl⟩
  by_cases hb : C.p w ∈ MarkedSphere.marks
  · obtain ⟨j, hj⟩ := hb
    obtain ⟨v, hv, ⟨A⟩⟩ := C.ramified j
    have hwv : w = v := by
      rcases (C.fibers v w).mp (hv.trans hj) with h | h
      · exact h
      · exact h.trans ((C.fixed_iff v).mpr ⟨j, hv.symm⟩)
    subst w
    refine ⟨C.p '' (A.upstairs ∩ S), image_mono inter_subset_right,
      open_image_patch C.p A.open_upstairs A.open_downstairs A.maps A.isOpenMap_restrict hS,
      ⟨v, ⟨A.contains_w, hwS⟩, rfl⟩⟩
  · obtain ⟨A⟩ := C.unbranched (C.p w) hb
    have hm : MapsTo C.p (C.p ⁻¹' A.region) A.region := fun _ h ↦ h
    refine ⟨C.p '' ((C.p ⁻¹' A.region) ∩ S), image_mono inter_subset_right,
      open_image_patch C.p (A.open_region.preimage C.p.continuous) A.open_region hm
        A.isOpenMap_restrict hS, ⟨w, ⟨A.contains, hwS⟩, rfl⟩⟩

/-- Compactness of the fixed polygon and Hausdorffness of the sphere. -/
theorem Cover.isClosedMap (C : Cover) : IsClosedMap C.p := C.p.continuous.isClosedMap

/-- General open/closed-map argument: one singleton fiber forces the full
preimage of a connected set to be connected. No π₁ calculation is needed. -/
theorem connected_preimage_of_singleton_fiber
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (ho : IsOpenMap p) (hc : IsClosedMap p)
    (_hs : Function.Surjective p) {D : Set Y} (hD : IsConnected D)
    {b : Y} (hb : b ∈ D) {w : X} (hw : p w = b)
    (hf : ∀ x, p x = b → x = w) : IsConnected (p ⁻¹' D) := by
  let q := D.restrictPreimage p
  have hqo : IsOpenMap q := ho.restrictPreimage D
  have hqc : IsClosedMap q := hc.restrictPreimage D
  have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD.isPreconnected
  have hpc : PreconnectedSpace (p ⁻¹' D) := preconnectedSpace_iff_clopen.mpr (by
    intro U hU
    by_cases hu : U = ∅
    · exact Or.inl hu
    right
    have hnU : U.Nonempty := Set.nonempty_iff_ne_empty.mpr hu
    have he : q '' U = univ := (IsClopen.eq_univ
      ⟨hqc U hU.isClosed, hqo U hU.isOpen⟩ (hnU.image q))
    by_contra hnu
    have hnV : Uᶜ.Nonempty := by simpa only [Set.nonempty_compl] using hnu
    have hev : q '' Uᶜ = univ := (IsClopen.eq_univ
      ⟨hqc _ hU.compl.isClosed, hqo _ hU.compl.isOpen⟩ (hnV.image q))
    have hbU : (⟨b, hb⟩ : D) ∈ q '' U := he ▸ mem_univ _
    have hbV : (⟨b, hb⟩ : D) ∈ q '' Uᶜ := hev ▸ mem_univ _
    obtain ⟨u, hu, heu⟩ := hbU
    obtain ⟨v, hv, hev⟩ := hbV
    have huv : u = v := Subtype.ext ((hf u (congrArg Subtype.val heu)).trans
      (hf v (congrArg Subtype.val hev)).symm)
    exact hv (huv ▸ hu))
  exact ⟨⟨w, by simpa only [mem_preimage, hw] using hb⟩,
    isPreconnected_iff_preconnectedSpace.mpr hpc⟩

/-- A branch point in a connected region joins the two sheets. -/
theorem Cover.connected_preimage (C : Cover) {D : Set Sphere} (hD : IsConnected D)
    {j : MarkedSphere.Mark} (hj : MarkedSphere.mark j ∈ D) :
    IsConnected (C.p ⁻¹' D) := by
  obtain ⟨w, hw, hu⟩ := branch_fiber_unique C j
  exact connected_preimage_of_singleton_fiber C.isOpenMap C.isClosedMap C.surjective
    hD hj hw (fun x hx ↦ hu x hx)

/-- Full preimages, rather than chosen components, are deck-invariant. -/
theorem Cover.preimage_deck (C : Cover) (Z : Set Sphere) :
    C.deck '' (C.p ⁻¹' Z) = C.p ⁻¹' Z := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [mem_preimage, deck_over C] using hy
  · intro hx
    exact ⟨C.deck x, by simpa only [mem_preimage, deck_over C] using hx,
      C.deck_square x⟩

end Topo.GenusTwoCoverInputs
