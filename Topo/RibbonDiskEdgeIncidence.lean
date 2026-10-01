import Topo.OpenEdgeLocalFlatness
import Topo.RibbonComponentTransport

/-! Propagate face-closure incidence along a connected open edge, then read
the fixed C3 label at the band midpoint outside all vertex disks. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)

/-- A face approaching the chart's base point approaches every open-edge
point in that chart. One flank contains a point of the face; its
preconnectedness puts the entire flank in that same true component. -/
theorem face_closure_in_local_sides {e : E} {x : Space}
    (L : OpenEdgeLocalSides G e x) {f : F} (hx : x ∈ closure (P.face f))
    {y : Space} (hy : y ∈ (G.arc e).interior) (hyL : y ∈ L.neighborhood) :
    y ∈ closure (P.face f) := by
  obtain ⟨z, hzL, hzf⟩ :=
    mem_closure_iff.mp hx L.neighborhood L.open_neighborhood L.mem_neighborhood
  have hz := L.cover ⟨hzL, P.face_subset f hzf⟩
  have flank_face (b : Bool) (hzb : z ∈ L.flank b) : L.flank b ⊆ P.face f := by
    have hs : L.flank b ⊆ connectedComponentIn G.graphᶜ z :=
      (L.flank_preconnected b).subset_connectedComponentIn hzb
        (fun _ h ↦ (L.flank_subset b h).2)
    rwa [P.component f hzf] at hs
  rcases hz with hz | hz
  · exact closure_mono (flank_face false hz) (L.axis_closure y hy hyL false)
  · exact closure_mono (flank_face true hz) (L.axis_closure y hy hyL true)

/-- Incidence with a fixed face closure is relatively open as well as closed
along the connected open edge. Hence one incident point forces all points. -/
theorem edge_subset_face_closure_of_local_flatness
    (H : G.OpenEdgeLocalFlatness) {e : E} {f : F} {x : Space}
    (hx : x ∈ (G.arc e).interior) (hxf : x ∈ closure (P.face f)) :
    (G.arc e).interior ⊆ closure (P.face f) := by
  let A := {z : Space // z ∈ (G.arc e).interior ∧ z ∈ closure (P.face f)}
  let L : ∀ z : A, OpenEdgeLocalSides G e z.1 :=
    fun z ↦ Classical.choice (H e z.1 z.2.1)
  let U : Set Space := ⋃ z : A, (L z).neighborhood
  have hU : IsOpen U := isOpen_iUnion (fun z ↦ (L z).open_neighborhood)
  have hxU : x ∈ U := Set.mem_iUnion.mpr
    ⟨⟨x, hx, hxf⟩, (L ⟨x, hx, hxf⟩).mem_neighborhood⟩
  have local_subset : (G.arc e).interior ∩ U ⊆ closure (P.face f) := by
    rintro y ⟨hy, hyU⟩
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hyU
    exact P.face_closure_in_local_sides (L z) z.2.2 hy hz
  have hcover : (G.arc e).interior ⊆ U ∪ (closure (P.face f))ᶜ := by
    intro y hy
    by_cases hf : y ∈ closure (P.face f)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨y, hy, hf⟩, (L ⟨y, hy, hf⟩).mem_neighborhood⟩)
    · exact Or.inr hf
  intro y hy
  by_contra hyf
  obtain ⟨z, hze, hzU, hzf⟩ := (arc_interior_connected (G.arc e)).isPreconnected
    U (closure (P.face f))ᶜ hU isClosed_closure.isOpen_compl hcover
    ⟨x, hx, hxU⟩ ⟨y, hy, hyf⟩
  exact hzf (local_subset ⟨hze, hzU⟩)

/-- The stronger, Q-independent incidence statement. The midpoint uses
the existing exact core and attachment fields to avoid every vertex disk. -/
theorem edgeFaceIncidence_of_local_flatness (H : G.OpenEdgeLocalFlatness) :
    P.EdgeFaceIncidence := by
  intro e f x hx hxf
  let : Nonempty F := ⟨f⟩
  have ht : (0 : unitInterval) < mid ∧ mid < 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have hm := N.midpoint_mem_edge e
  have hmf := P.edge_subset_face_closure_of_local_flatness H hx hxf hm
  exact P.edge_face_incidence_outside_disks e f hm
    (fun v ↦ N.band_interior_not_disk e mid mid ht v) hmf

/-- In particular, this discharges the sole PartitionComponentBridge retained-disk obligation,
including points on disk boundaries. Endpoints are excluded by `interior`. -/
theorem retainedDiskEdgeFaceIncidence_of_local_flatness
    (H : G.OpenEdgeLocalFlatness) : P.RetainedDiskEdgeFaceIncidence := by
  intro Q e _he v _hv x hx _hxd f hxf
  exact P.edgeFaceIncidence_of_local_flatness H e f x hx hxf

end Topo.ClassicalInputs.PlanarComplement
