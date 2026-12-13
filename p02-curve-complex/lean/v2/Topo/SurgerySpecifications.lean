import Topo.HatcherSurgery

/-! Frozen geometric work interfaces. These are tasks to prove, not new
classical inputs. No interface mentions ranks, simplicial replacements,
descent chains, or contractibility. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.SurgerySpecifications
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

/-- An exhibited proper push and a pairing of its physical beta crossings.
The target consists of actual retained points, not a cardinal bound. -/
structure PushData {β : Arc} {w : SegmentWitness β.1} {a : ProperArc}
    (D : CutData w a) (E S : Set Space) where
  arc : ProperArc
  homotopy : ProperHomotopy D.raw arc
  inside : arc.toArc.interior ⊆ interior E
  avoids : Disjoint arc.toArc.interior S
  transverse : FiniteCrossings arc.toArc β
  pairing : {x : Space // x ∈ arc.toArc.interior ∩ β.interior} ↪
    {x : Space // x ∈ D.retained (β := β)}

/-- Task A: an old-free actual disk side for a non-loop raw branch. -/
def NonloopDiskSide : Prop :=
  ∀ (β : Arc) (w : SegmentWitness β.1) (a : ProperArc) (D : CutData w a),
    FiniteCrossings a.toArc β → Essential D.raw.carrier → D.raw.first ≠ D.raw.last →
    ∃ E : Set Space, ∃ P : DiskPatch E,
      D.raw.carrier ⊆ frontier E ∧ Disjoint a.toArc.interior (interior E)

/-- Task B: loop-side beta control, consuming an actual disk and obstacles. -/
def LoopCrossingPush : Prop :=
  ∀ (β : Arc) (w : SegmentWitness β.1) (a : ProperArc) (D : CutData w a),
    FiniteCrossings a.toArc β → Essential D.raw.carrier → D.raw.first = D.raw.last →
    ∀ (E : Set Space) (P : DiskPatch E), frontier E = D.raw.carrier →
      Disjoint a.toArc.interior (interior E) →
      ∀ S : Set Space, IsClosed S → marks ⊆ S → Disjoint (D.raw.carrier \ marks) S →
        Nonempty (PushData D E S)

/-- Task C: the same physical control along a boundary subarc with distinct ends.
It does not consume Task A; its disk is an exhibited local input. -/
def NonloopCrossingPush : Prop :=
  ∀ (β : Arc) (w : SegmentWitness β.1) (a : ProperArc) (D : CutData w a),
    FiniteCrossings a.toArc β → Essential D.raw.carrier → D.raw.first ≠ D.raw.last →
    ∀ (E : Set Space) (P : DiskPatch E), D.raw.carrier ⊆ frontier E →
      Disjoint a.toArc.interior (interior E) →
      ∀ S : Set Space, IsClosed S → marks ⊆ S → Disjoint (D.raw.carrier \ marks) S →
        Nonempty (PushData D E S)

theorem push_of_specs (hJ : JordanSchoenflies) (hSide : NonloopDiskSide)
    (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush)
    {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)
    (hf : FiniteCrossings a.toArc β) (he : Essential D.raw.carrier)
    {S : Set Space} (hS : IsClosed S) (hmS : marks ⊆ S)
    (hrawS : Disjoint (D.raw.carrier \ marks) S) :
    ∃ E : Set Space, ∃ P : DiskPatch E,
      Disjoint a.toArc.interior (interior E) ∧ Nonempty (PushData D E S) := by
  by_cases hloop : D.raw.first = D.raw.last
  · obtain ⟨E, ⟨P⟩, hE, hfree⟩ := D.exists_old_free_disk_side hJ hloop
    exact ⟨E, P, hfree, hLoop β w a D hf he hloop E P hE hfree S hS hmS hrawS⟩
  · obtain ⟨E, P, hfront, hfree⟩ := hSide β w a D hf he hloop
    exact ⟨E, P, hfree,
      hNonloop β w a D hf he hloop E P hfront hfree S hS hmS hrawS⟩

theorem step_of_firstCut (hJ : JordanSchoenflies) (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) (hSide : NonloopDiskSide)
    (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush)
    {ht : RelativeTameness} {hg : GraphGeneralPosition} {β : EssentialArc}
    {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    {w : SegmentWitness β.1.1} (P : FiniteFirstCut ht hg β F hF f w) :
    Nonempty (SurgeryStep ht hg β F hF f) := by
  let S := relevantCarrier P.family P.source ∪ marks
  have hS : IsClosed S := (relevantCarrier_closed P.family P.source).union marks_finite.isClosed
  have hmS : marks ⊆ S := Set.subset_union_right
  have hrawS : Disjoint (P.cut.data.raw.carrier \ marks) S := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    rcases hs with hs | hs
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hs
      exact Set.disjoint_left.mp (P.spectators_safe v.2) hx ⟨hv, hx.2⟩
    · exact hx.2 hs
  obtain ⟨E, _, hfree, ⟨Q⟩⟩ := push_of_specs hJ hSide hLoop hNonloop P.cut.data
    P.old_transverse P.cut.essential hS hmS hrawS
  have hi := ambient_of_properlyHomotopic ci cl P.cut.essential
    ⟨P.cut.data.raw, Q.arc, rfl, rfl, ⟨Q.homotopy⟩⟩
  let b : EssentialArc := ⟨Q.arc.toArc, (isotopic_essential hi).mp P.cut.essential⟩
  have hle : crossingCount b.1 β.1 ≤ P.cut.data.retained.ncard := by
    let := (P.cut.data.retained_finite P.old_transverse).to_subtype
    exact Nat.card_le_card_of_injective Q.pairing Q.pairing.injective
  have hlower : crossingRank ht hg β (classOf b) < crossingRank ht hg β (f.toFun P.source) :=
    (crossingRank_le ht hg β (classOf b) ⟨b, rfl, Q.transverse, rfl⟩).trans_lt
      (hle.trans_lt P.retained_strict_bound)
  have hparam : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
    Subtype.ext P.cut.old_carrier
  have hd : ∀ v ∈ affectedLabels F hF f P.source,
      Disjoint b.1.interior (P.family.rep v).1.interior := by
    intro v hv
    by_cases he : v = f.toFun P.source
    · rw [he, P.source_image, ← hparam]
      exact hfree.symm.mono_left Q.inside
    · have hvrel : v ∈ relevantLabels F hF f P.source := Finset.mem_erase.mpr ⟨he, hv⟩
      apply Q.avoids.mono_right
      intro x hx
      exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvrel⟩, hx.1⟩)
  refine ⟨{
    source := P.source
    replacement := classOf b
    source_used := P.source_used
    lower := hlower
    joined := ?_ }⟩
  intro t ht hu
  apply join_face_of_representatives P.family (face_image_subset F hF f ht) (f.map_face t ht) b
  intro v hv
  exact hd v (mem_affectedLabels.mpr ⟨t, ht, hu, hv⟩)

/-- General supplier for every finite source and every positive map, against
any oriented non-loop base (its actual SegmentWitness is explicit). -/
theorem surgery_supplier (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (c2b : ArcNonseparation)
    (hJ : JordanSchoenflies) (hSide : NonloopDiskSide)
    (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush)
    (β : EssentialArc) (w : SegmentWitness β.1.1) :
    ∀ (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A),
      0 < finiteComplexity ht hg β F hF f → Nonempty (SurgeryStep ht hg β F hF f) := by
  intro F hF f hp
  obtain ⟨P⟩ := exists_finiteFirstCut ht hg ci cl hm c2b β w F hF f hp
  exact step_of_firstCut hJ ci cl hSide hLoop hNonloop P

theorem finite_inclusions_null_of_specs (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (c2b : ArcNonseparation)
    (hJ : JordanSchoenflies) (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (hSide : NonloopDiskSide) (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush)
    (β : EssentialArc) (w : SegmentWitness β.1.1) : A.FiniteInclusionsNull := by
  intro F hFA hF
  have step : ∀ f : VertexMap F A, ¬ f.InStar (classOf β) →
      ∃ g : VertexMap F A, f.Contiguous g ∧
        finiteComplexity ht hg β F hF g < finiteComplexity ht hg β F hF f := by
    intro f hn
    have hp : 0 < finiteComplexity ht hg β F hF f := Nat.pos_of_ne_zero
      (fun he ↦ hn ((finiteComplexity_zero_iff ht hg hc hs β F hF f).mp he))
    obtain ⟨S⟩ := surgery_supplier ht hg ci cl hm c2b hJ hSide hLoop hNonloop β w F hF f hp
    exact ⟨S.next, S.contiguous, S.decreases⟩
  obtain ⟨g, hchain, hstar⟩ := VertexMap.exists_chain_to_star (classOf β)
    (finiteComplexity ht hg β F hF) step (VertexMap.ofInclusion hFA)
  exact inclusion_nullhomotopic_of_chain F hFA (classOf β) g hchain hstar

/-- The supplier with the real base and its orientation already supplied;
only the approved classical inputs and three work proofs remain as parameters. -/
theorem base_surgery_supplier (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (c2b : ArcNonseparation)
    (hJ : JordanSchoenflies) (hSide : NonloopDiskSide)
    (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush) :
    ∀ (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A),
      0 < finiteComplexity ht hg (Concrete.base c2b) F hF f →
        Nonempty (SurgeryStep ht hg (Concrete.base c2b) F hF f) :=
  surgery_supplier ht hg ci cl hm c2b hJ hSide hLoop hNonloop
    (Concrete.base c2b) Concrete.betaWitness

theorem contractible_of_specs (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (c2b : ArcNonseparation)
    (hJ : JordanSchoenflies) (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (hSide : NonloopDiskSide) (hLoop : LoopCrossingPush) (hNonloop : NonloopCrossingPush) :
    ContractibleSpace A.Realization := by
  let β := Concrete.base c2b
  let w : SegmentWitness β.1.1 := Concrete.betaWitness
  exact A.contractible_of_finiteInclusionsNull
    ⟨A.vertex (classOf β) (singleton_face _)⟩
    (finite_inclusions_null_of_specs ht hg ci cl hm c2b hJ hc hs hSide hLoop hNonloop β w)

end Topo.MarkedSphere.SurgerySpecifications
