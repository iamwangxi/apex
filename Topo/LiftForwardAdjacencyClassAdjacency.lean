import Topo.LiftForwardAdjacencyForward

/-! The forward implication on actual quotient classes, phrased using the
 graph of the full-preimage dictionary.  This relation contains only curve
 objects and carrier equalities; it assumes no adjacency conclusion. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere ClassicalInputs GenusTwoCoverInputs
local instance (priority := 10000) vertexDecidableEq : DecidableEq GenusTwo.Vertex :=
  Classical.decEq _

/-- The graph of the full-preimage operation, before existence/bijection
of that operation is supplied by the separate dictionary construction. -/
def LiftRelation (C : Cover) (v : ArcClass) (u : GenusTwo.Vertex) : Prop :=
  ∃ a : Arc, ∃ c : GenusTwo.Curve,
    ArcClass.mk a = v ∧ c.1 = C.p ⁻¹' a.1 ∧ SurfaceCurves.classOf c = u

theorem curve_preimage_transport (C : Cover) (hl : UnbranchedHomotopyLifting)
    {a b : Arc} (hab : AmbientIsotopic marks a.1 b.1)
    (c : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) :
    ∃ d : GenusTwo.Curve, d.1 = C.p ⁻¹' b.1 ∧
      SurfaceCurves.classOf d = SurfaceCurves.classOf c := by
  obtain ⟨H, hH⟩ := hab
  let d := c.mapHomeomorph ((C.liftIsotopy hl H).slice 1)
  have hd : d.1 = C.p ⁻¹' b.1 := by
    change (C.liftIsotopy hl H).slice 1 '' c.1 = _
    rw [hc, C.liftIsotopy_image_preimage hl H, hH]
  refine ⟨d, hd, ?_⟩
  apply (SurfaceCurves.classOf_eq_iff _ _).mpr
  rw [hd, hc]
  exact (C.isotopic_preimages hl ⟨H, hH⟩).symm

/-- Any chosen representative of a related downstairs class has an actual
upstairs curve object in the related class; HL proves the transport. -/
theorem LiftRelation.representative (C : Cover) (hl : UnbranchedHomotopyLifting)
    {v : ArcClass} {u : GenusTwo.Vertex} (h : LiftRelation C v u)
    (a : Arc) (ha : ArcClass.mk a = v) :
    ∃ c : GenusTwo.Curve, c.1 = C.p ⁻¹' a.1 ∧ SurfaceCurves.classOf c = u := by
  obtain ⟨b, d, hb, hd, hdu⟩ := h
  have hba : AmbientIsotopic marks b.1 a.1 :=
    (ArcClass.mk_eq_iff b a).mp (hb.trans ha.symm)
  obtain ⟨c, hc, hcd⟩ := curve_preimage_transport C hl hba d hd
  exact ⟨c, hc, hcd.trans hdu⟩

/-- The precise class-level forward adjacency statement of Proposition 6.1,
for all full-preimage curve classes, without assuming the reverse direction
or either direction of the class dictionary's bijectivity. -/
theorem forward_class_adjacency (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting)
    (v w : GenusTwoSphere.Vertex) (u t : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) (hw : LiftRelation C w.1.1 t)
    (hadj : GenusTwoSphere.Adjacent v w) : GenusTwo.geometricIntersection u t ≤ 1 := by
  obtain ⟨a, b, ha, hb, hd⟩ := hadj.1
  have hma : ArcClass.mk a.1 = v.1.1 := congrArg Subtype.val ha
  have hmb : ArcClass.mk b.1 = w.1.1 := congrArg Subtype.val hb
  have hna : ¬ a.1.Loop := by
    change ¬ (MarkedSphere.classOf a).Loop
    rw [ha]
    exact v.2
  have hnb : ¬ b.1.Loop := by
    change ¬ (MarkedSphere.classOf b).Loop
    rw [hb]
    exact w.2
  have he : a.1.ends ≠ b.1.ends := by
    change (MarkedSphere.classOf a).ends ≠ (MarkedSphere.classOf b).ends
    rw [ha, hb]
    exact hadj.2
  obtain ⟨c, hc, hcu⟩ := hv.representative C hl a.1 hma
  obtain ⟨d, hdc, hdt⟩ := hw.representative C hl b.1 hmb
  have hi := forward_geometric_intersection_le_one C hcompat hT hl a.1 b.1 hna hnb hd he c d hc hdc
  simpa only [hcu, hdt] using hi

theorem forward_C1_edge (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting)
    (v w : GenusTwoSphere.Vertex) (u t : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) (hw : LiftRelation C w.1.1 t)
    (hadj : GenusTwoSphere.Adjacent v w) (hut : u ≠ t) :
    {u, t} ∈ GenusTwo.K.faces := by
  classical
  exact (SurfaceCurves.C1_edge_iff hut).mpr
    (forward_class_adjacency C hcompat hT hl v w u t hv hw hadj)

end Topo.LiftForwardAdjacency
