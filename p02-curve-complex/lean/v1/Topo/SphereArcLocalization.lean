import Topo.SphereGoodLinkFlag
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Localization in a single actual complementary component

The connectedness arguments for both intervals and based circles are proved
from their parametrizations. No extra surface-topology input is used here.
-/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere
open ClassicalInputs
local instance : DecidableEq Vertex := Classical.decEq _

theorem SegmentWitness.interior_image {Z : Set Space} (w : SegmentWitness Z) :
    w.param '' Set.Ioo (0 : unitInterval) 1 = Z \ marks := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨w.image.subset (Set.mem_range_self t),
      w.avoids t (unitInterval.pos_iff_ne_zero.mp ht.1)
        (unitInterval.lt_one_iff_ne_one.mp ht.2)⟩
  · rintro ⟨hx, hm⟩
    rw [← w.image] at hx
    obtain ⟨t, rfl⟩ := hx
    have h0 : t ≠ 0 := by
      intro he
      exact hm ⟨w.first, (he ▸ w.start).symm⟩
    have h1 : t ≠ 1 := by
      intro he
      exact hm ⟨w.last, (he ▸ w.finish).symm⟩
    exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr h0,
      unitInterval.lt_one_iff_ne_one.mpr h1⟩, rfl⟩

theorem CircleWitness.interior_image {Z : Set Space} (w : CircleWitness Z) :
    w.param '' ({1}ᶜ : Set Circle) = Z \ marks := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨w.image.subset (Set.mem_range_self z), w.avoids z hz⟩
  · rintro ⟨hx, hm⟩
    rw [← w.image] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z, ?_, rfl⟩
    intro he
    exact hm ⟨w.base, (he ▸ w.based).symm⟩

/-- The interior of a loop arc is the image of a PUNCTURED circle, not the
image of an injective closed interval with coincident endpoints. -/
theorem Arc.interior_connected (a : Arc) : IsConnected a.interior := by
  rcases a.2 with hseg | hcircle
  · obtain ⟨w⟩ := hseg
    rw [Arc.interior, ← w.interior_image]
    exact (isConnected_Ioo (show (0 : unitInterval) < 1 by norm_num)).image
      w.param w.continuous.continuousOn
  · obtain ⟨w⟩ := hcircle
    rw [Arc.interior, ← w.interior_image]
    exact (Circle.isPathConnected_compl_singleton 1).isConnected.image
      w.param w.continuous.continuousOn

/-- Interior disjointness places an arc in the actual complement of the
entire graph, including its isolated marked vertices. -/
theorem interior_subset_graph_compl {E : Type} [Fintype E] (G : ArcSystem E)
    (a : Arc) (ha : ∀ e, Disjoint a.interior (G.arc e).interior) :
    a.interior ⊆ G.graphᶜ := by
  intro x hx hgraph
  rcases hgraph with hgraph | hvertex
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hgraph
    exact Set.disjoint_left.mp (ha e) hx ⟨he, hx.2⟩
  · obtain ⟨i, _, hi⟩ := hvertex
    exact hx.2 ⟨i, hi⟩

/-- Lemma 10.1's last assertion as containment in a genuine connected
component; no combinatorial face chart is assumed. -/
theorem arc_in_single_complementary_component {E : Type} [Fintype E]
    (G : ArcSystem E) (a : Arc)
    (ha : ∀ e, Disjoint a.interior (G.arc e).interior) :
    ∃ x ∈ G.graphᶜ, a.interior ⊆ connectedComponentIn G.graphᶜ x := by
  obtain ⟨x, hx⟩ := a.interior_connected.nonempty
  have hsub := interior_subset_graph_compl G a ha
  exact ⟨x, hsub hx, a.interior_connected.isPreconnected.subset_connectedComponentIn hx hsub⟩

/-- The class definition of a link vertex is equivalent to existence of a
representative off the SPECIFIED graph. The class and endpoint restrictions
are independent of the chosen fixed realization. -/
theorem linkVertex_iff_relative_rep (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) (r₀ : Vertex → EssentialArc)
    (hr₀ : ∀ w ∈ S.1, classOf (r₀ w) = w)
    (hd₀ : ∀ v ∈ S.1, ∀ w ∈ S.1, v ≠ w → Disjoint (r₀ v).1.interior (r₀ w).1.interior)
    (v : Vertex) :
    v ∈ LinkVertices S ↔ v ∉ S.1 ∧ ¬ v.Loop ∧
      (∀ w ∈ S.1, ¬ w.Loop → v.ends ≠ w.ends) ∧
      ∃ a : EssentialArc, classOf a = v ∧
        ∀ w ∈ S.1, Disjoint a.1.interior (r₀ w).1.interior := by
  constructor
  · rintro ⟨hnS, hnloop, hcompat, hends⟩
    let G := obstacles S.1 r₀ hd₀
    have hd : ∀ e, Disjointable v.rep.1 (G.arc e) := fun e ↦
      disjointable_of_classes v.rep (r₀ e.1) v.rep_class (hr₀ e.1 e.2)
        (hcompat e.1 e.2)
    obtain ⟨a, ha, ho⟩ := G.disjoin_essential ht hg hc hs v.rep hd
    exact ⟨hnS, hnloop, hends, a, ha.trans v.rep_class, fun w hw ↦ ho ⟨w, hw⟩⟩
  · rintro ⟨hnS, hnloop, hends, a, ha, ho⟩
    exact ⟨hnS, hnloop, fun w hw ↦ ⟨a, r₀ w, ha, hr₀ w hw, ho w hw⟩, hends⟩

/-- A link vertex has an original-graph complement representative localized
in ONE actual face, while every original edge remains exactly unchanged. -/
theorem linkVertex_in_single_face (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) (r₀ : Vertex → EssentialArc)
    (hr₀ : ∀ w ∈ S.1, classOf (r₀ w) = w)
    (hd₀ : ∀ v ∈ S.1, ∀ w ∈ S.1, v ≠ w → Disjoint (r₀ v).1.interior (r₀ w).1.interior)
    (v : Vertex) (hv : v ∈ LinkVertices S) :
    ∃ a : EssentialArc, classOf a = v ∧
      ∃ x ∈ (obstacles S.1 r₀ hd₀).graphᶜ,
        a.1.interior ⊆ connectedComponentIn (obstacles S.1 r₀ hd₀).graphᶜ x := by
  obtain ⟨_, _, _, a, ha, ho⟩ := (linkVertex_iff_relative_rep ht hg hc hs S r₀ hr₀ hd₀ v).mp hv
  exact ⟨a, ha, arc_in_single_complementary_component (obstacles S.1 r₀ hd₀) a.1
    (fun e ↦ ho e.1 e.2)⟩

end Topo.MarkedSphere
