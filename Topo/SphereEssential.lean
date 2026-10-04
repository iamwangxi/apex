import Topo.SphereArcs
import Mathlib.Topology.Connected.Basic

/-! Definition 2.3 and the precise classical boundary in Observation 2.4. -/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere

abbrev ClosedDisc := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- A separating disc side. `U,V` are the two nonempty connected open
complementary regions. The closed side is a closed disc, its boundary is the
arc, and it contains no marked points away from that boundary. -/
structure DiscSeparation (Z : Set Space) where
  U : Set Space
  V : Set Space
  open_U : IsOpen U
  open_V : IsOpen V
  connected_U : IsConnected U
  connected_V : IsConnected V
  disjoint : Disjoint U V
  complement : U ∪ V = Zᶜ
  disc : Nonempty (closure U ≃ₜ ClosedDisc)
  boundary : frontier U = Z
  no_marks : closure U ∩ marks ⊆ Z

def Essential (Z : Set Space) : Prop := ¬ Nonempty (DiscSeparation Z)

/-- The closed disc meets the marking exactly at the arc endpoints. -/
theorem DiscSeparation.mark_intersection {Z : Set Space} (w : DiscSeparation Z) :
    closure w.U ∩ marks = Z ∩ marks := by
  apply Set.Subset.antisymm
  · intro x hx
    exact ⟨w.no_marks hx, hx.2⟩
  · intro x hx
    have hf : x ∈ frontier w.U := by simpa only [w.boundary] using hx.1
    exact ⟨frontier_subset_closure hf, hx.2⟩

def DiscSeparation.map {Z : Set Space} (w : DiscSeparation Z)
    (h : FixedHomeomorph) : DiscSeparation (h.1 '' Z) where
  U := h.1 '' w.U
  V := h.1 '' w.V
  open_U := h.1.isOpenMap _ w.open_U
  open_V := h.1.isOpenMap _ w.open_V
  connected_U := h.1.isConnected_image.mpr w.connected_U
  connected_V := h.1.isConnected_image.mpr w.connected_V
  disjoint := by
    apply Set.disjoint_left.mpr
    rintro x ⟨a, ha, hax⟩ ⟨b, hb, hbx⟩
    have hab : a = b := h.1.injective (hax.trans hbx.symm)
    exact Set.disjoint_left.mp w.disjoint ha (hab.symm ▸ hb)
  complement := by rw [← Set.image_union, w.complement, h.1.image_compl]
  disc := by
    obtain ⟨d⟩ := w.disc
    exact ⟨((Homeomorph.setCongr (h.1.image_closure w.U).symm).trans
      (h.1.isEmbedding.homeomorphImage (closure w.U)).symm).trans d⟩
  boundary := by rw [← h.1.image_frontier, w.boundary]
  no_marks := by
    intro x hx
    rw [← h.1.image_closure] at hx
    obtain ⟨y, hy, rfl⟩ := hx.1
    exact ⟨y, w.no_marks ⟨hy, (h.mem_marks y).mp hx.2⟩, rfl⟩

theorem essential_image (h : FixedHomeomorph) (Z : Set Space) :
    Essential (h.1 '' Z) ↔ Essential Z := by
  constructor
  · intro he ⟨w⟩
    exact he ⟨w.map h⟩
  · intro he ⟨w⟩
    have wm := w.map h.symm
    have hi : h.1.symm '' (h.1 '' Z) = Z := by rw [Set.image_image]; simp
    exact he ⟨hi ▸ wm⟩

theorem isotopic_essential {Z Z' : Set Space} (h : AmbientIsotopic marks Z Z') :
    Essential Z ↔ Essential Z' := by
  obtain ⟨H, rfl⟩ := h
  exact (essential_image (isotopySlice H 1) Z).symm

/-- Any exhibited two-sided separation contradicts nonseparation. -/
theorem DiscSeparation.not_preconnected {Z : Set Space} (w : DiscSeparation Z) :
    ¬ IsPreconnected Zᶜ := by
  intro hc
  have hs : Zᶜ ⊆ w.U ∪ w.V := by rw [w.complement]
  rcases hc.subset_or_subset w.open_U w.open_V w.disjoint hs with hu | hv
  · obtain ⟨x, hx⟩ := w.connected_V.nonempty
    have hxc : x ∈ Zᶜ := w.complement ▸ Or.inr hx
    exact Set.disjoint_left.mp w.disjoint (hu hxc) hx
  · obtain ⟨x, hx⟩ := w.connected_U.nonempty
    have hxc : x ∈ Zᶜ := w.complement ▸ Or.inl hx
    exact Set.disjoint_left.mp w.disjoint hx (hv hxc)

theorem essential_of_nonseparating {Z : Set Space} (hc : IsPreconnected Zᶜ) :
    Essential Z := fun ⟨w⟩ ↦ w.not_preconnected hc

/-- Named classical input: the complement of an embedded closed interval in
the 2-sphere is connected (the Jordan--Schoenflies theorem for arcs).
This is a proposition to be supplied, not a new kernel assumption. -/
def JordanArcNonseparation : Prop :=
  ∀ (Z : Set Space), Nonempty (SegmentWitness Z) → IsPreconnected Zᶜ

/-- Observation 2.4, conditional only on the displayed classical arc theorem. -/
theorem nonloop_essential (jordan : JordanArcNonseparation) (a : Arc) (ha : ¬ a.Loop) :
    Essential a.1 := essential_of_nonseparating (jordan a.1 (a.nonloop_iff_segment.mp ha))

theorem inessential_is_loop (jordan : JordanArcNonseparation) (a : Arc)
    (ha : ¬ Essential a.1) : a.Loop := by
  by_contra hn
  exact ha (nonloop_essential jordan a hn)

end Topo.MarkedSphere
