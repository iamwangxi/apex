import Topo.LiftReverseAdjacencyReverse

/-! Adapters for a separately constructed BranchedArcDictionary dictionary.  Only graph
membership, injectivity, nonseparation, and existing HL/Jordan inputs occur;
no adjacency theorem is requested from that dictionary. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open MarkedSphere SurfaceCurves GenusTwoCoverInputs LiftForwardAdjacency

/-- Well-definedness of LiftForwardAdjacency's graph: equal downstairs classes give equal
upstairs classes.  The proof transports to one literal representative. -/
theorem lift_relation_functional (C : Cover) (hl : UnbranchedHomotopyLifting)
    (v : ArcClass) (u t : GenusTwo.Vertex)
    (hu : LiftRelation C v u) (ht : LiftRelation C v t) : u = t := by
  obtain ⟨a, c, ha, hc, hcu⟩ := hu
  obtain ⟨d, hd, hdt⟩ := ht.representative C hl a ha
  have hcd : c = d := Subtype.ext (hc.trans hd.symm)
  rw [← hcu, ← hdt, hcd]

theorem liftClassInjective_of_map (C : Cover) (hl : UnbranchedHomotopyLifting)
    (ψ : GenusTwoSphere.Vertex → GenusTwo.Vertex)
    (hgraph : ∀ v, LiftRelation C v.1.1 (ψ v))
    (hinj : Function.Injective ψ) : LiftClassInjective C := by
  intro v w u hv hw
  apply hinj
  exact (lift_relation_functional C hl _ _ _ (hgraph v) hv).trans
    (lift_relation_functional C hl _ _ _ hw (hgraph w))

/-- If BranchedArcDictionary exposes its map only on essential vertices, the already named
Jordan arc-nonseparation input lets one recover the all-nonloop object
interface.  This adapter adds no new classical proposition. -/
theorem nonloopLiftObjects_of_map (C : Cover) (hl : UnbranchedHomotopyLifting)
    (hJ : JordanArcNonseparation) (ψ : GenusTwoSphere.Vertex → GenusTwo.Vertex)
    (hgraph : ∀ v, LiftRelation C v.1.1 (ψ v))
    (hn : ∀ v, ¬ Separating (ψ v)) : NonloopLiftObjects C := by
  intro a hna
  let v : GenusTwoSphere.Vertex := ⟨⟨ArcClass.mk a, nonloop_essential hJ a hna⟩, hna⟩
  obtain ⟨c, hc, hcv⟩ := (hgraph v).representative C hl a rfl
  refine ⟨c, hc, ?_⟩
  have hvn := hn v
  simpa only [← hcv, separating_classOf] using hvn

/-- Direct plug-in theorem for a dictionary map with its own proved graph
and injectivity.  Surjectivity is unnecessary for the adjacency equivalence. -/
theorem dictionary_adjacency_iff (C : Cover) (hl : UnbranchedHomotopyLifting)
    (hJ : JordanArcNonseparation) (hcompat : C.ConeCompatible)
    (hT : ClassicalInputs.RelativeTameness) (hMC : SymmetricMappingClasses)
    (hDCC : DisjointPairCoordinates) (hOCC : CrossingPairCoordinates)
    (ψ : GenusTwoSphere.Vertex → GenusTwo.Vertex)
    (hgraph : ∀ v, LiftRelation C v.1.1 (ψ v))
    (hinj : Function.Injective ψ) (hn : ∀ v, ¬ Separating (ψ v))
    (v w : GenusTwoSphere.Vertex) (hvw : v ≠ w) :
    GenusTwo.geometricIntersection (ψ v) (ψ w) ≤ 1 ↔ GenusTwoSphere.Adjacent v w := by
  have hne : ψ v ≠ ψ w := fun he ↦ hvw (hinj he)
  exact class_adjacency_iff C (nonloopLiftObjects_of_map C hl hJ ψ hgraph hn)
    (liftClassInjective_of_map C hl ψ hgraph hinj) hcompat hT hl hMC hDCC hOCC
    v w (ψ v) (ψ w) (hgraph v) (hgraph w) hne

end Topo.LiftReverseAdjacency
