import Topo.ArcFiniteRealization
import Topo.DiskFlag
import Topo.FlagSuccessor

/-! # RealArcFlagness: simultaneous realization, exact relative realization, and flagness

All conclusions concern SixMarkedSphereArcs's actual ambient-isotopy quotient and existential
face predicate. The four classical parameters are visible in each theorem.
-/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere
open ClassicalInputs

/-- Build obstacles directly from the SPECIFIED face representatives. -/
def obstacles (s : Finset Vertex) (r : Vertex → EssentialArc)
    (hd : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior) :
    ArcSystem {v : Vertex // v ∈ s} where
  arc v := (r v.1).1
  vertices := s.biUnion (fun v ↦ (r v).1.ends)
  endpoints_mem v i hi := Finset.mem_biUnion.mpr ⟨v.1, v.2, hi⟩
  disjoint v w hne := hd v.1 v.2 w.1 w.2 (fun he ↦ hne (Subtype.ext he))

/-- The prescribed obstacle graph is exactly ΓS, with no unused marked
point silently added as an isolated graph vertex. -/
theorem obstacles_graph (s : Finset Vertex) (r : Vertex → EssentialArc)
    (hd : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Disjoint (r v).1.interior (r w).1.interior) :
    (obstacles s r hd).graph = ⋃ v ∈ s, (r v).1.1 := by
  ext x
  constructor
  · rintro (he | hv)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
      exact Set.mem_iUnion.mpr ⟨e.1, Set.mem_iUnion.mpr ⟨e.2, he⟩⟩
    · obtain ⟨i, hi, hix⟩ := hv
      obtain ⟨v, hv, hiv⟩ := Finset.mem_biUnion.mp hi
      apply Set.mem_iUnion.mpr
      refine ⟨v, Set.mem_iUnion.mpr ⟨hv, ?_⟩⟩
      exact hix ▸ (mem_endpoints (r v).1.1 i).mp hiv
  · intro hx
    obtain ⟨v, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hv, hx⟩ := Set.mem_iUnion.mp hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hx⟩)

/-- Relative realization with the old arcs equal as SUBSETS, not just isotopic.
The fixed family can contain based loops and several arcs with the same ends.
Only the new, disjoint class labels need pairwise compatibility. -/
theorem relative_realization (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S t : Finset Vertex) (r₀ : Vertex → EssentialArc)
    (hr₀ : ∀ v ∈ S, classOf (r₀ v) = v)
    (hd₀ : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (r₀ v).1.interior (r₀ w).1.interior)
    (_hst : Disjoint S t)
    (hpair : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → InteriorDisjoint v w)
    (hcross : ∀ v ∈ t, ∀ w ∈ S, InteriorDisjoint v w) :
    ∃ r : Vertex → EssentialArc,
      (∀ v ∈ S, r v = r₀ v) ∧
      (∀ v ∈ S ∪ t, classOf (r v) = v) ∧
      ∀ v ∈ S ∪ t, ∀ w ∈ S ∪ t, v ≠ w →
        Disjoint (r v).1.interior (r w).1.interior := by
  let G := obstacles S r₀ hd₀
  have hobs : ∀ v ∈ t, ∀ e, Disjointable v.rep.1 (G.arc e) := by
    intro v hv e
    exact disjointable_of_classes v.rep (r₀ e.1) v.rep_class (hr₀ e.1 e.2)
      (hcross v hv e.1 e.2)
  obtain ⟨r₁, hr₁, hd₁, ho⟩ := realize_finset_relative ht hg hc hs G t hpair hobs
  let r : Vertex → EssentialArc := fun v ↦ if v ∈ S then r₀ v else r₁ v
  refine ⟨r, ?_, ?_, ?_⟩
  · intro v hv
    simp [r, hv]
  · intro v hv
    by_cases hvS : v ∈ S
    · simpa [r, hvS] using hr₀ v hvS
    · have hvt : v ∈ t := (Finset.mem_union.mp hv).resolve_left hvS
      simpa [r, hvS] using hr₁ v hvt
  · intro v hv w hw hvw
    by_cases hvS : v ∈ S
    · by_cases hwS : w ∈ S
      · simpa [r, hvS, hwS] using hd₀ v hvS w hwS hvw
      · have hwt : w ∈ t := (Finset.mem_union.mp hw).resolve_left hwS
        simpa [r, hvS, hwS, G, obstacles] using (ho w hwt ⟨v, hvS⟩).symm
    · have hvt : v ∈ t := (Finset.mem_union.mp hv).resolve_left hvS
      by_cases hwS : w ∈ S
      · simpa [r, hvS, hwS, G, obstacles] using ho v hvt ⟨w, hwS⟩
      · have hwt : w ∈ t := (Finset.mem_union.mp hw).resolve_left hwS
        simpa [r, hvS, hwS] using hd₁ v hvt w hwt hvw

/-- Every prescribed face has compatible new classes realized in its ORIGINAL
complement. The result extends the given realization, not a new choice of S. -/
theorem relative_realization_face (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S t : Finset Vertex) (r₀ : Vertex → EssentialArc)
    (hr₀ : ∀ v ∈ S, classOf (r₀ v) = v)
    (hd₀ : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Disjoint (r₀ v).1.interior (r₀ w).1.interior)
    (hst : Disjoint S t)
    (hpair : ∀ v ∈ t, ∀ w ∈ t, v ≠ w → InteriorDisjoint v w)
    (hcross : ∀ v ∈ t, ∀ w ∈ S, InteriorDisjoint v w) :
    IsFace (S ∪ t) ∧ ∃ r : Vertex → EssentialArc,
      (∀ v ∈ S, r v = r₀ v) ∧
      (∀ v ∈ t, classOf (r v) = v) ∧
      (∀ v ∈ t, ∀ w ∈ t, v ≠ w → Disjoint (r v).1.interior (r w).1.interior) ∧
      ∀ v ∈ t, ∀ w ∈ S, Disjoint (r v).1.interior (r₀ w).1.interior := by
  obtain ⟨r, hfix, hr, hd⟩ := relative_realization ht hg hc hs S t r₀ hr₀ hd₀ hst hpair hcross
  refine ⟨⟨r, hr, hd⟩, r, hfix,
    fun v hv ↦ hr v (Finset.mem_union_right S hv),
    fun v hv w hw hn ↦ hd v (Finset.mem_union_right S hv) w (Finset.mem_union_right S hw) hn,
    ?_⟩
  intro v hv w hw
  rw [← hfix w hw]
  apply hd v (Finset.mem_union_right S hv) w (Finset.mem_union_left t hw)
  intro he
  exact Finset.disjoint_left.mp hst hw (he ▸ hv)

/-- The zero-intersection simultaneous-realization consequence of Theorem 3.13,
proved by finite induction and disk moves, with no geodesic representatives. -/
theorem simultaneous_realization (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (s : Finset Vertex)
    (hpair : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → InteriorDisjoint v w) : IsFace s := by
  let G : ArcSystem Empty := {
    arc := fun e ↦ nomatch e
    vertices := ∅
    endpoints_mem := fun e ↦ nomatch e
    disjoint := fun e ↦ nomatch e }
  obtain ⟨r, hr, hd, _⟩ := realize_finset_relative ht hg hc hs G s hpair
    (fun _ _ e ↦ nomatch e)
  exact ⟨r, hr, hd⟩

/-- The EXISTENTIAL face definition is now proved equivalent to cliques. -/
theorem isFace_iff_pairwise (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) (s : Finset Vertex) :
    IsFace s ↔ ∀ v ∈ s, ∀ w ∈ s, v ≠ w → InteriorDisjoint v w := by
  constructor
  · rintro ⟨r, hr, hd⟩ v hv w hw hn
    exact ⟨r v, r w, hr v hv, hr w hw, hd v hv w hw hn⟩
  · exact simultaneous_realization ht hg hc hs s

/-- Flagness of the genuine SixMarkedSphereArcs complex, in LocalDiskArcs's singleton/edge convention. -/
theorem arcComplex_flagDisk (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) : A.IsFlagDisk := by
  intro s _ he
  apply simultaneous_realization ht hg hc hs s
  intro v hv w hw hn
  apply (edge_iff_interiorDisjoint hn).mp
  convert he v hv w hw hn using 1 <;> ext x <;> simp

/-- Flagness in the pre-existing RelativeConeRetraction convention, including diagonal pairs. -/
theorem arcComplex_flag (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) : A.IsFlag := by
  intro s he
  apply simultaneous_realization ht hg hc hs s
  intro v hv w hw hn
  apply (edge_iff_interiorDisjoint hn).mp
  convert he v hv w hw using 1 <;> ext x <;> simp

end Topo.MarkedSphere
