import Topo.SphereArcComplex

/-! The representative-level edge predicate for the genuine arc complex. -/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere

theorem isFace_iff_explicit_nonisotopic (s : Finset Vertex) :
    IsFace s ↔ ∃ r : Vertex → EssentialArc,
      (∀ v ∈ s, classOf (r v) = v) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w →
        Disjoint (r v).1.interior (r w).1.interior) ∧
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w →
        ¬ AmbientIsotopic marks (r v).1.1 (r w).1.1 := by
  constructor
  · rintro ⟨r, hr, hd⟩
    exact ⟨r, hr, hd, fun _ hv _ hw hn ↦ representatives_nonisotopic hr hv hw hn⟩
  · rintro ⟨r, hr, hd, _⟩
    exact ⟨r, hr, hd⟩

def InteriorDisjoint (v w : Vertex) : Prop :=
  ∃ a b : EssentialArc, classOf a = v ∧ classOf b = w ∧
    Disjoint a.1.interior b.1.interior

theorem InteriorDisjoint.symm {v w : Vertex} (h : InteriorDisjoint v w) :
    InteriorDisjoint w v := by
  obtain ⟨a, b, ha, hb, hd⟩ := h
  exact ⟨b, a, hb, ha, hd.symm⟩

theorem edge_iff_interiorDisjoint {v w : Vertex} (hne : v ≠ w) :
    {v, w} ∈ arcComplex.faces ↔ InteriorDisjoint v w := by
  constructor
  · rintro ⟨r, hr, hd⟩
    exact ⟨r v, r w, hr v (by simp), hr w (by simp), hd v (by simp) w (by simp) hne⟩
  · rintro ⟨a, b, ha, hb, hd⟩
    let r : Vertex → EssentialArc := fun x ↦ if x = v then a else b
    refine ⟨r, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simpa [r] using ha
      · simpa [r, Ne.symm hne] using hb
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact False.elim (hxy rfl)
      · simpa [r, Ne.symm hne] using hd
      · simpa [r, Ne.symm hne] using hd.symm
      · exact False.elim (hxy rfl)

theorem Arc.map_interior (a : Arc) (h : FixedHomeomorph) :
    h.1 '' a.interior = (a.map h).interior := by
  apply Set.Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, fun hm ↦ hy.2 ((h.mem_marks y).mp hm)⟩
  · rintro x ⟨⟨y, hy, rfl⟩, hm⟩
    exact ⟨y, ⟨hy, fun hmy ↦ hm ((h.mem_marks y).mpr hmy)⟩, rfl⟩

theorem map_interiors_disjoint (h : FixedHomeomorph) {a b : Arc}
    (hd : Disjoint a.interior b.interior) :
    Disjoint (a.map h).interior (b.map h).interior := by
  rw [← a.map_interior, ← b.map_interior]
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have hyz : y = z := h.1.injective (hyx.trans hzx.symm)
  exact Set.disjoint_left.mp hd hy (hyz.symm ▸ hz)

def EssentialArc.map (a : EssentialArc) (h : FixedHomeomorph) : EssentialArc :=
  ⟨a.1.map h, (essential_image h a.1.1).mpr a.2⟩

theorem classOf_isotopy_map (a : EssentialArc) (H : AmbientIsotopy marks) :
    classOf a = classOf (a.map (isotopySlice H 1)) :=
  (classOf_eq_iff _ _).mpr ⟨H, rfl⟩

end Topo.MarkedSphere
