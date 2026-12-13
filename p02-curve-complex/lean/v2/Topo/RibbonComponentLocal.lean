import Topo.FinitePartitionComponents
import Topo.RibbonLocalNeighborhood
import Topo.SphereFinitePunctures
import Mathlib.Topology.Separation.Connected

/-! Local facts for the fixed SphereRibbonBridge partition. The face-puncture and local
neighborhood obligations are kept separate from these proved facts. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} (N : RegularNeighborhood G)

/-- At a restored vertex every incident edge is deleted. -/
theorem incident_deleted {Q : Finset E} {v : Mark}
    (hv : v ∉ usedMarks G Q) {e : E} (he : v ∈ (G.arc e).ends) : e ∉ Q := by
  intro heQ
  exact hv (Finset.mem_biUnion.mpr ⟨e, heQ, he⟩)

theorem band_interior_not_disk (e : E) (t s : unitInterval)
    (ht : 0 < t ∧ t < 1) (v : G.Vertex) :
    N.band e (t, s) ∉ Set.range (N.vertexDisk v) := by
  intro hv
  have hi : N.band e (t, s) ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) :=
    ⟨⟨(t, s), rfl⟩, hv⟩
  rw [N.attach e v] at hi
  rcases hi with hi | hi
  · split_ifs at hi with h
    · obtain ⟨q, hq⟩ := hi
      have he := congrArg Prod.fst ((N.band_embedding e).injective hq)
      exact (ne_of_gt ht.1) he.symm
    · exact hi
  · split_ifs at hi with h
    · obtain ⟨q, hq⟩ := hi
      have he := congrArg Prod.fst ((N.band_embedding e).injective hq)
      exact (ne_of_lt ht.2) he.symm
    · exact hi

theorem band_interior_not_marks (e : E) (t s : unitInterval)
    (ht : 0 < t ∧ t < 1) : N.band e (t, s) ∉ marks := by
  intro hm
  have hn : N.band e (t, s) ∈ N.carrier := by
    rw [N.union]
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, ⟨(t, s), rfl⟩⟩)
  have hv : N.band e (t, s) ∈ G.vertexSet := N.marks_exact ▸ ⟨hn, hm⟩
  obtain ⟨v, hv, he⟩ := hv
  exact N.band_interior_not_disk e t s ht ⟨v, hv⟩
    ⟨discCenter, (N.vertex_center ⟨v, hv⟩).trans he⟩

theorem band_interior_graph_iff (e : E) (t s : unitInterval)
    (ht : 0 < t ∧ t < 1) : N.band e (t, s) ∈ G.graph ↔ s = mid := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      have hni : N.band e (t, s) ∉ ⋃ v, interior (Set.range (N.vertexDisk v)) := by
        intro h
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
        exact N.band_interior_not_disk e t s ht v (interior_subset hv)
      have hc : N.band e (t, s) ∈ Set.range (fun q ↦ N.band j (q, mid)) :=
        (N.core j) ▸ ⟨hj, hni⟩
      obtain ⟨q, hq⟩ := hc
      have hej : j = e := by
        by_contra hn
        exact Set.disjoint_left.mp (N.band_disjoint j e hn)
          ⟨(q, mid), rfl⟩ ⟨(t, s), hq.symm⟩
      subst j
      exact (congrArg Prod.snd ((N.band_embedding e).injective hq)).symm
    · obtain ⟨v, hv, he⟩ := hx
      exact False.elim (N.band_interior_not_disk e t s ht ⟨v, hv⟩
        ⟨discCenter, (N.vertex_center ⟨v, hv⟩).trans he⟩)
  · rintro rfl
    have hc : N.band e (t, mid) ∈ (G.arc e).1 := by
      have h : N.band e (t, mid) ∈ Set.range (fun q ↦ N.band e (q, mid)) := ⟨t, rfl⟩
      rw [← N.core e] at h
      exact h.1
    exact Or.inl (Set.mem_iUnion.mpr ⟨e, hc⟩)

theorem midpoint_mem_edge (e : E) : N.band e (mid, mid) ∈ (G.arc e).interior := by
  have ht : (0 : unitInterval) < mid ∧ mid < 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  have hg := (N.band_interior_graph_iff e mid mid ht).mpr rfl
  have hm := N.band_interior_not_marks e mid mid ht
  rcases hg with hg | ⟨v, _, he⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hg
    have hc : N.band e (mid, mid) ∈ (G.arc e).1 := by
      have h : N.band e (mid, mid) ∈ Set.range (fun q ↦ N.band e (q, mid)) := ⟨mid, rfl⟩
      rw [← N.core e] at h
      exact h.1
    exact ⟨hc, hm⟩
  · exact False.elim (hm ⟨v, he⟩)

end Topo.ClassicalInputs.RegularNeighborhood

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

/-- No mark is isolated in the sphere, so removing the six marks is dense
in every open full-graph face. This does not yet assert connectedness. -/
theorem face_subset_closure_atom (f : F) : P.face f ⊆ closure (P.atomCarrier (.face f)) := by
  letI := sphere_connected
  letI : Nontrivial Space := ⟨⟨mark 0, mark 1, fun h ↦ by
    have he := mark_injective h
    norm_num at he⟩⟩
  have hd : Dense (marksᶜ : Set Space) := by
    convert dense_univ.sdiff_finite marks_finite using 1
    ext x
    simp
  exact hd.open_subset_closure_inter (P.open_face f)

theorem face_atom_nonempty (f : F) : (P.atomCarrier (.face f)).Nonempty := by
  letI := sphere_connected
  letI : Nontrivial Space := ⟨⟨mark 0, mark 1, fun h ↦ by
    have he := mark_injective h
    norm_num at he⟩⟩
  have hd : Dense (marksᶜ : Set Space) := by
    convert dense_univ.sdiff_finite marks_finite using 1
    ext x
    simp
  exact hd.inter_open_nonempty _ (P.open_face f) (P.connected_face f).nonempty

theorem face_atom_connected (f : F) : IsConnected (P.atomCarrier (.face f)) :=
  open_connected_sdiff_finite (P.open_face f) (P.connected_face f) marks_finite

theorem atom_nonempty (a : Budget.Atom E F) : (P.atomCarrier a).Nonempty := by
  cases a with
  | mark v => exact ⟨mark v, rfl⟩
  | edge e => exact (arc_interior_connected (G.arc e)).nonempty
  | face f => exact P.face_atom_nonempty f

theorem band_lower_mem_atom (e : E) (t s : unitInterval)
    (ht : 0 < t ∧ t < 1) (hs : s < mid) :
    N.band e (t, s) ∈ P.atomCarrier (.face (P.side (e, P.sideChoice e))) := by
  let g : unitInterval → Space := fun q ↦ N.band e (t, q)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hm : (0 : unitInterval) < mid := by change (0 : ℝ) < 1 / 2; norm_num
  have hc := (isConnected_Ico hm).image g hg.continuousOn
  have hsub : g '' Set.Ico 0 mid ⊆ G.graphᶜ := by
    rintro x ⟨q, hq, rfl⟩ hx
    exact (ne_of_lt hq.2) ((N.band_interior_graph_iff e t q ht).mp hx)
  have hside : g 0 ∈ P.face (P.side (e, P.sideChoice e)) := by
    cases he : P.sideChoice e
    · simpa only [g, he, sideCurve, Bool.false_eq_true, ↓reduceIte] using
        P.sideCurve_mem_face (e, false) t
    · simpa only [g, he, sideCurve, ↓reduceIte, unitInterval.symm_symm] using
        P.sideCurve_mem_face (e, true) (unitInterval.symm t)
  have h0 : g 0 ∈ g '' Set.Ico 0 mid := ⟨0, ⟨le_rfl, hm⟩, rfl⟩
  have hf := hc.isPreconnected.subset_connectedComponentIn h0 hsub
  rw [P.component _ hside] at hf
  exact ⟨hf ⟨s, ⟨bot_le, hs⟩, rfl⟩, N.band_interior_not_marks e t s ht⟩

theorem band_upper_mem_atom (e : E) (t s : unitInterval)
    (ht : 0 < t ∧ t < 1) (hs : mid < s) :
    N.band e (t, s) ∈ P.atomCarrier (.face (P.side (e, !P.sideChoice e))) := by
  let g : unitInterval → Space := fun q ↦ N.band e (t, q)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hm : mid < (1 : unitInterval) := by change (1 / 2 : ℝ) < 1; norm_num
  have hc := (isConnected_Ioc hm).image g hg.continuousOn
  have hsub : g '' Set.Ioc mid 1 ⊆ G.graphᶜ := by
    rintro x ⟨q, hq, rfl⟩ hx
    exact (ne_of_gt hq.1) ((N.band_interior_graph_iff e t q ht).mp hx)
  have hside : g 1 ∈ P.face (P.side (e, !P.sideChoice e)) := by
    cases he : P.sideChoice e
    · simpa only [g, he, sideCurve, ↓reduceIte, Bool.false_eq_true, Bool.not_false,
        unitInterval.symm_symm] using P.sideCurve_mem_face (e, true) (unitInterval.symm t)
    · simpa only [g, he, sideCurve, ↓reduceIte, Bool.false_eq_true, Bool.not_true] using
        P.sideCurve_mem_face (e, false) t
  have h1 : g 1 ∈ g '' Set.Ioc mid 1 := ⟨1, ⟨hm, le_rfl⟩, rfl⟩
  have hf := hc.isPreconnected.subset_connectedComponentIn h1 hsub
  rw [P.component _ hside] at hf
  exact ⟨hf ⟨s, ⟨hs, le_top⟩, rfl⟩, N.band_interior_not_marks e t s ht⟩

/-- A point of the restored open edge is in the closure of each of its two
fixed full-graph face atoms. This is proved by the actual transverse band. -/
theorem edge_side_closure (d : E × Bool) :
    ((G.arc d.1).interior ∩ closure (P.atomCarrier (.face (P.side d)))).Nonempty := by
  rcases d with ⟨e, b⟩
  have ht : (0 : unitInterval) < mid ∧ mid < 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  let g : unitInterval → Space := fun q ↦ N.band e (mid, q)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_const.prodMk continuous_id)
  refine ⟨N.band e (mid, mid), N.midpoint_mem_edge e, ?_⟩
  by_cases hb : b = P.sideChoice e
  · subst b
    have hsub : g '' Set.Ico 0 mid ⊆ P.atomCarrier (.face (P.side (e, P.sideChoice e))) := by
      rintro x ⟨s, hs, rfl⟩
      exact P.band_lower_mem_atom e mid s ht hs.2
    apply closure_mono hsub
    apply hg.continuousOn.image_closure
    refine ⟨mid, ?_, rfl⟩
    rw [closure_Ico (ne_of_lt ht.1)]
    exact ⟨le_of_lt ht.1, le_rfl⟩
  · have hb' : b = !P.sideChoice e := by
      cases b <;> cases he : P.sideChoice e <;> simp_all
    rw [hb']
    have hsub : g '' Set.Ioc mid 1 ⊆ P.atomCarrier (.face (P.side (e, !P.sideChoice e))) := by
      rintro x ⟨s, hs, rfl⟩
      exact P.band_upper_mem_atom e mid s ht hs.1
    apply closure_mono hsub
    apply hg.continuousOn.image_closure
    refine ⟨mid, ?_, rfl⟩
    rw [closure_Ioc (ne_of_lt ht.2)]
    exact ⟨le_rfl, le_of_lt ht.2⟩

theorem edge_face_connected
    (hc : ∀ f, IsConnected (P.atomCarrier (.face f))) (d : E × Bool) :
    IsConnected (P.atomCarrier (.edge d.1) ∪ P.atomCarrier (.face (P.side d))) :=
  FinitePartition.connected_union_of_mem_closure (arc_interior_connected (G.arc d.1))
    (hc _) (P.edge_side_closure d)

/-- Even at the short sides of a band, a graph face meeting the band has
one of that band's two fixed side labels. -/
theorem band_face_label (e : E) (f : F) {x : Space}
    (he : x ∈ Set.range (N.band e)) (hf : x ∈ P.face f) :
    P.side (e, false) = f ∨ P.side (e, true) = f := by
  obtain ⟨⟨t, s⟩, rfl⟩ := he
  have hsm : s ≠ mid := by
    intro h
    subst s
    have hcore : N.band e (t, mid) ∈ (G.arc e).1 := by
      have h : N.band e (t, mid) ∈ Set.range (fun q ↦ N.band e (q, mid)) := ⟨t, rfl⟩
      rw [← N.core e] at h
      exact h.1
    exact P.face_subset f hf (Or.inl (Set.mem_iUnion.mpr ⟨e, hcore⟩))
  let g : unitInterval → Space := fun q ↦ N.band e (q, s)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hd : closure (Set.Ioo (0 : unitInterval) 1) = Set.univ := by
    rw [closure_Ioo (by norm_num : (0 : unitInterval) ≠ 1)]
    exact Set.eq_univ_of_forall fun q ↦ ⟨bot_le, le_top⟩
  have hxcl : g t ∈ closure (g '' Set.Ioo 0 1) :=
    hg.continuousOn.image_closure ⟨t, hd.symm ▸ Set.mem_univ t, rfl⟩
  rcases lt_or_gt_of_ne hsm with hs | hs
  · have hsub : g '' Set.Ioo 0 1 ⊆ P.face (P.side (e, P.sideChoice e)) := by
      rintro y ⟨q, hq, rfl⟩
      exact (P.band_lower_mem_atom e q s hq hs).1
    have hlabel := P.face_of_closure (closure_mono hsub hxcl) hf
    cases hb : P.sideChoice e
    · exact Or.inl (by simpa only [hb] using hlabel)
    · exact Or.inr (by simpa only [hb] using hlabel)
  · have hsub : g '' Set.Ioo 0 1 ⊆ P.face (P.side (e, !P.sideChoice e)) := by
      rintro y ⟨q, hq, rfl⟩
      exact (P.band_upper_mem_atom e q s hq hs).1
    have hlabel := P.face_of_closure (closure_mono hsub hxcl) hf
    cases hb : P.sideChoice e
    · exact Or.inr (by simpa only [hb, Bool.not_false] using hlabel)
    · exact Or.inl (by simpa only [hb, Bool.not_true] using hlabel)

theorem mark_edge_connected {v : Mark} {e : E} (he : v ∈ P.ribbon.ends e) :
    IsConnected (P.atomCarrier (.mark v) ∪ P.atomCarrier (.edge e)) := by
  apply FinitePartition.connected_union_of_mem_closure isConnected_singleton
    (arc_interior_connected (G.arc e))
  refine ⟨mark v, rfl, ?_⟩
  change mark v ∈ closure (G.arc e).interior
  rw [arc_closure_interior]
  exact (mem_endpoints (G.arc e) v).mp (by simpa only [ribbon_ends, Arc.ends] using he)

theorem unused_mark_face_connected
    (hG : G.vertices = usedMarks G Finset.univ)
    (hc : ∀ f, IsConnected (P.atomCarrier (.face f)))
    {v : Mark} {f : F} (hv : v ∉ P.ribbon.used Finset.univ)
    (hf : P.ribbon.unusedFace v = f) :
    IsConnected (P.atomCarrier (.mark v) ∪ P.atomCarrier (.face f)) := by
  apply FinitePartition.connected_union_of_mem_closure isConnected_singleton (hc f)
  exact ⟨mark v, rfl, P.face_subset_closure_atom f
    ((P.ribbon_unusedFace hG v hv f).mp hf)⟩

/-- A whole full-graph face, including its unused marks, lies in the region
that contains its face atom. Thus openness is already proved at these points. -/
theorem face_subset_region (hG : G.vertices = usedMarks G Finset.univ)
    {Q : Finset E} {r : Finset (Budget.Atom E F)} (hr : P.ribbon.IsRegion Q r)
    {f : F} (hf : Budget.Atom.face f ∈ r) : P.face f ⊆ P.realize r := by
  intro x hx
  by_cases hm : x ∈ marks
  · obtain ⟨v, rfl⟩ := hm
    have hv : v ∉ P.ribbon.used Finset.univ := by
      rw [ribbon_used, ← hG]
      exact fun h ↦ P.face_subset f hx ((mark_mem_graph G v).mpr h)
    have hvQ : v ∉ P.ribbon.used Q := by
      rw [ribbon_used]
      intro h
      exact hv (by rw [ribbon_used]; exact
        Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_univ Q) h)
    have hvr : Budget.Atom.mark v ∈ r := hr.2.2 _ hf _
      ((P.ribbon.mem_active_mark Q v).mpr hvQ)
      (Or.inr ⟨hv, (P.ribbon_unusedFace hG v hv f).mpr hx⟩)
    exact (P.mark_mem_realize r v).mpr hvr
  · exact FinitePartition.mem_support.mpr ⟨.face f, hf, hx, hm⟩

end Topo.ClassicalInputs.PlanarComplement
