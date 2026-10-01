import Topo.ClassicalInputs
import Topo.BranchRadialNormalizationProper

/-! Exact scope of the frozen C1 input.  This module deliberately does not
replace it by a finite-graph tameness assertion with unmarked crossing vertices. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute
open MarkedSphere ClassicalInputs

def pairSystem (a b : Arc) (hd : Disjoint a.interior b.interior) : ArcSystem Bool where
  arc i := if i then b else a
  vertices := a.ends ∪ b.ends
  endpoints_mem i := by
    cases i
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
  disjoint i j hij := by
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hij rfl).elim

theorem tame_disjoint_pair (hT : RelativeTameness) (a b : Arc)
    (hd : Disjoint a.interior b.interior) :
    ∃ H : AmbientIsotopy marks,
      OctahedralPL (H.slice 1 '' a.1) ∧ OctahedralPL (H.slice 1 '' b.1) ∧
      Disjoint (a.map (isotopySlice H 1)).interior (b.map (isotopySlice H 1)).interior ∧
      ArcClass.mk a = ArcClass.mk (a.map (isotopySlice H 1)) ∧
      ArcClass.mk b = ArcClass.mk (b.map (isotopySlice H 1)) := by
  obtain ⟨H, hH⟩ := hT Bool (pairSystem a b hd)
  exact ⟨H, hH false, hH true, map_interiors_disjoint _ hd,
    BranchRadialNormalization.arc_class_preserved a H, BranchRadialNormalization.arc_class_preserved b H⟩

/-- Finiteness of crossings does not remove the disjointness requirement in C1. -/
theorem crossing_pair_not_pairSystem (a b : Arc)
    (hx : (a.interior ∩ b.interior).Nonempty) (G : ArcSystem Bool)
    (ha : G.arc false = a) (hb : G.arc true = b) : False := by
  obtain ⟨x, hxa, hxb⟩ := hx
  have hd := G.disjoint false true (by decide)
  rw [ha, hb] at hd
  exact Set.disjoint_left.mp hd hxa hxb

end Topo.BranchRadialNormalizationPLRoute
