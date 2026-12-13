import Topo.JointMinimalPositionMinimalInput
import Topo.FiniteSurgeryChainCertificates

/-! Simultaneous minimal position in the existing ambient-isotopy quotient.
The new textbook input is visible; the finite family is never required to be
a simplex. One common ambient motion brings its base back to the fixed beta. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.JointMinimalPosition
open ClassicalInputs FiniteSurgeryChain
local instance (priority := 10000) jointMinimalPositionDecidableEq : DecidableEq Vertex := Classical.decEq Vertex

/-- First bridge: proper homotopy minima become minima over representatives
of the original ambient-isotopy classes. Both competitors may vary. -/
theorem exists_pairwise_minimal (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) (hm : FiniteSimultaneousMinimalPosition)
    (s : Finset Vertex) :
    ∃ r : Vertex → EssentialArc,
      (∀ v ∈ s, classOf (r v) = v) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → FiniteCrossings (r v).1 (r w).1) ∧
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ∀ a b : EssentialArc,
        classOf a = v → classOf b = w → FiniteCrossings a.1 b.1 →
        crossingCount (r v).1 (r w).1 ≤ crossingCount a.1 b.1 := by
  let E := {v : Vertex // v ∈ s}
  have hex : ∀ e : E, ∃ p : ProperArc, p.carrier = e.1.rep.1.1 :=
    fun e ↦ exists_proper_of_arc e.1.rep.1
  choose p hp using hex
  have he : ∀ e : E, HomotopicallyEssential (p e) := by
    intro e
    apply homotopicallyEssential_of_essential cl
    rw [hp e]
    exact e.1.rep.2
  have hd : ∀ e f : E, e ≠ f → ¬ ProperlyHomotopic (p e).carrier (p f).carrier := by
    intro e f hef h
    rw [hp e, hp f] at h
    have hi := ambient_of_properlyHomotopic ci cl e.1.rep.2 h
    have hclass := (classOf_eq_iff e.1.rep f.1.rep).mpr hi
    rw [Vertex.rep_class, Vertex.rep_class] at hclass
    exact hef (Subtype.ext hclass)
  obtain ⟨b, hb, hf, hmin⟩ := hm E p he hd
  have hi : ∀ e : E, AmbientIsotopic marks e.1.rep.1.1 (b e).toArc.1 := by
    intro e
    apply ambient_of_properlyHomotopic ci cl e.1.rep.2
    simpa only [hp e, ProperArc.toArc_carrier] using hb e
  let q : E → EssentialArc := fun e ↦ ⟨(b e).toArc, (isotopic_essential (hi e)).mp e.1.rep.2⟩
  have hq : ∀ e : E, classOf (q e) = e.1 := by
    intro e
    exact ((classOf_eq_iff e.1.rep (q e)).mpr (hi e)).symm.trans e.1.rep_class
  let r : Vertex → EssentialArc := fun v ↦ if hv : v ∈ s then q ⟨v, hv⟩ else v.rep
  have hr : ∀ v (hv : v ∈ s), r v = q ⟨v, hv⟩ := by
    intro v hv
    simp only [r, dite_eq_left hv]
  refine ⟨r, ?_, ?_, ?_⟩
  · intro v hv
    rw [hr v hv]
    exact hq ⟨v, hv⟩
  · intro v hv w hw hn
    rw [hr v hv, hr w hw]
    exact (finiteTransverse_iff _ _).mp (hf ⟨v, hv⟩ ⟨w, hw⟩
      (fun h ↦ hn (congrArg Subtype.val h)))
  · intro v hv w hw hn a c ha hc hac
    obtain ⟨a', ha'⟩ := exists_proper_of_arc a.1
    obtain ⟨c', hc'⟩ := exists_proper_of_arc c.1
    have haH : ProperlyHomotopic (p ⟨v, hv⟩).carrier a'.carrier := by
      rw [hp, ha']
      apply properlyHomotopic_of_ambient
      exact (classOf_eq_iff v.rep a).mp (v.rep_class.trans ha.symm)
    have hcH : ProperlyHomotopic (p ⟨w, hw⟩).carrier c'.carrier := by
      rw [hp, hc']
      apply properlyHomotopic_of_ambient
      exact (classOf_eq_iff w.rep c).mp (w.rep_class.trans hc.symm)
    have hac' : FiniteTransverse a' c' := by
      apply (finiteTransverse_iff _ _).mpr
      have hae : a'.toArc = a.1 := Subtype.ext ha'
      have hce : c'.toArc = c.1 := Subtype.ext hc'
      rw [hae, hce]
      exact hac
    have hle := hmin ⟨v, hv⟩ ⟨w, hw⟩ (fun h ↦ hn (congrArg Subtype.val h))
      a' c' haH hcH hac'
    rw [hr v hv, hr w hw]
    change properCrossingCount (b ⟨v, hv⟩) (b ⟨w, hw⟩) ≤ crossingCount a.1 c.1
    simpa only [properCrossingCount, ha', hc', crossingCount, Arc.interior] using hle

/-- Representatives for a finite full family, with beta literally fixed.
Only distinct compatible classes must have disjoint interiors. The base class
is deliberately excluded from finite transverse crossing/rank requirements. -/
structure JointMinimalFamily (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (s : Finset Vertex) where
  rep : Vertex → EssentialArc
  class_eq : ∀ v ∈ insert (classOf β) s, classOf (rep v) = v
  base_fixed : rep (classOf β) = β
  transverse : ∀ v ∈ insert (classOf β) s, ∀ w ∈ insert (classOf β) s,
    v ≠ w → FiniteCrossings (rep v).1 (rep w).1
  minimal : ∀ v ∈ s, v ≠ classOf β →
    crossingCount (rep v).1 β.1 = crossingRank ht hg β v
  compatible : ∀ v ∈ insert (classOf β) s, ∀ w ∈ insert (classOf β) s,
    v ≠ w → {v, w} ∈ A.faces → Disjoint (rep v).1.interior (rep w).1.interior

/-- The JointMinimalPosition geometric gate. This uses the new textbook input plus C4i/C4ls
already present in the final theorem. No face hypothesis is made about s. -/
theorem joint_minimal_representatives (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (β : EssentialArc) (s : Finset Vertex) :
    Nonempty (JointMinimalFamily ht hg β s) := by
  let t := insert (classOf β) s
  have hβ : classOf β ∈ t := Finset.mem_insert_self _ _
  obtain ⟨r, hr, hf, hmin⟩ := exists_pairwise_minimal ci cl hm t
  have hi : AmbientIsotopic marks (r (classOf β)).1.1 β.1.1 :=
    (classOf_eq_iff _ _).mp (hr _ hβ)
  obtain ⟨H, hH⟩ := hi
  let h := isotopySlice H 1
  let r' : Vertex → EssentialArc := fun v ↦ (r v).map h
  have hbase : r' (classOf β) = β := Subtype.ext (Subtype.ext hH)
  have hr' : ∀ v ∈ t, classOf (r' v) = v := by
    intro v hv
    exact (classOf_isotopy_map (r v) H).symm.trans (hr v hv)
  have hf' : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → FiniteCrossings (r' v).1 (r' w).1 := by
    intro v hv w hw hn
    exact (hf v hv w hw hn).map h
  have hcount : ∀ v w, crossingCount (r' v).1 (r' w).1 = crossingCount (r v).1 (r w).1 :=
    fun v w ↦ crossingCount_map _ _ h
  refine ⟨⟨r', hr', hbase, hf', ?_, ?_⟩⟩
  · intro v hv hn
    have hvt : v ∈ t := Finset.mem_insert_of_mem hv
    have hfv : FiniteCrossings (r' v).1 β.1 := by
      rw [← hbase]
      exact hf' v hvt _ hβ hn
    apply Nat.le_antisymm
    · obtain ⟨a, ha, haf, hna⟩ := crossingRank_spec ht hg β v hn
      calc
        crossingCount (r' v).1 β.1 = crossingCount (r v).1 (r (classOf β)).1 := by
          exact (congrArg (fun b : EssentialArc ↦ crossingCount (r' v).1 b.1)
            hbase.symm).trans (hcount v (classOf β))
        _ ≤ crossingRank ht hg β v := (hmin v hvt _ hβ hn a β ha rfl haf).trans_eq hna
    · exact crossingRank_le ht hg β v ⟨r' v, hr' v hvt, hfv, rfl⟩
  · intro v hv w hw hn hedge
    have hd : InteriorDisjoint v w := by
      apply (edge_iff_interiorDisjoint hn).mp
      convert hedge using 1
      ext x
      simp
    obtain ⟨a, b, ha, hb, hab⟩ := hd
    have habf := FiniteCrossings.of_disjoint hab
    have hz : crossingCount (r' v).1 (r' w).1 = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [hcount]
      exact (hmin v hv w hw hn a b ha hb habf).trans_eq
        ((crossingCount_eq_zero_iff habf).mpr hab)
    exact (crossingCount_eq_zero_iff (hf' v hv w hw hn)).mp hz

end Topo.MarkedSphere.JointMinimalPosition
