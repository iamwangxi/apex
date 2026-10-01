import Topo.IndependentDeletion

/-! The weak realization satisfies the pushout mapping property of Proposition 6.7. -/
noncomputable section
open Topology Convexity
namespace Topo.Complex.BlockCover
universe u v w
variable {V : Type u} {ι : Type v} {Z : Type w} [TopologicalSpace Z]
variable {K L : Topo.Complex V} {B : ι → Topo.Complex V}
variable (C : BlockCover K L B) (fL : C(L.Realization, Z))
variable (fB : ∀ i, C((B i).Realization, Z))
variable (agree : ∀ i (x : ((B i).inter L).Realization),
  fB i (inclusion inter_subset_left x) = fL (inclusion inter_subset_right x))

open Classical in
def gluedMap (x : K.Realization) : Z :=
  if hx : x.1.weights.support ∈ L.faces then fL ⟨x.1, hx⟩
  else fB (C.index x hx) ⟨x.1, C.index_mem x hx⟩

theorem gluedMap_target (x : L.Realization) :
    C.gluedMap fL fB (inclusion C.target_subset x) = fL x := by
  unfold gluedMap
  split_ifs with hx
  · rfl
  · exact (hx x.2).elim

include agree in
theorem gluedMap_block (i : ι) (x : (B i).Realization) :
    C.gluedMap fL fB (inclusion (C.block_subset i) x) = fB i x := by
  let y := inclusion (C.block_subset i) x
  by_cases hy : y.1.weights.support ∈ L.faces
  · change C.gluedMap fL fB y = _
    rw [gluedMap, dite_eq_left hy]
    exact (agree i ⟨x.1, x.2, hy⟩).symm
  · have hi : C.index y hy = i := by
      by_contra hn
      exact hy (C.overlap (C.index y hy) i hn ⟨C.index_mem y hy, x.2⟩)
    change C.gluedMap fL fB y = _
    rw [gluedMap, dite_eq_right hy]
    have he (j : ι) (hji : j = i) (hjx : y.1.weights.support ∈ (B j).faces) :
        fB j ⟨y.1, hjx⟩ = fB i x := by
      subst j
      rfl
    exact he (C.index y hy) hi (C.index_mem y hy)

include agree in
theorem continuous_gluedMap : Continuous (C.gluedMap fL fB) := by
  rw [K.continuous_iff]
  intro s
  rcases C.cover s.1 s.2 with hL | ⟨i, hB⟩
  · let t : L.Face := ⟨s.1, hL⟩
    have he : C.gluedMap fL fB ∘ K.faceInclusion s = fL ∘ L.faceInclusion t := by
      funext x
      exact C.gluedMap_target fL fB (L.faceInclusion t x)
    rw [he]
    exact fL.continuous.comp (L.continuous_faceInclusion t)
  · let t : (B i).Face := ⟨s.1, hB⟩
    have he : C.gluedMap fL fB ∘ K.faceInclusion s = fB i ∘ (B i).faceInclusion t := by
      funext x
      exact C.gluedMap_block fL fB agree i ((B i).faceInclusion t x)
    rw [he]
    exact (fB i).continuous.comp ((B i).continuous_faceInclusion t)

include agree in
/-- Compatible maps on the target and blocks extend uniquely and continuously.
This is the mapping-out universal property, including infinitely many blocks. -/
theorem existsUnique_gluing : ∃! f : C(K.Realization, Z),
    (∀ x : L.Realization, f (inclusion C.target_subset x) = fL x) ∧
    (∀ i (x : (B i).Realization), f (inclusion (C.block_subset i) x) = fB i x) := by
  let f : C(K.Realization, Z) := ⟨C.gluedMap fL fB, C.continuous_gluedMap fL fB agree⟩
  refine ⟨f, ⟨C.gluedMap_target fL fB, C.gluedMap_block fL fB agree⟩, ?_⟩
  rintro g ⟨hgL, hgB⟩
  ext x
  rcases C.cover _ x.2 with hxL | ⟨i, hxi⟩
  · exact (hgL ⟨x.1, hxL⟩).trans (C.gluedMap_target fL fB ⟨x.1, hxL⟩).symm
  · exact (hgB i ⟨x.1, hxi⟩).trans (C.gluedMap_block fL fB agree i ⟨x.1, hxi⟩).symm

end Topo.Complex.BlockCover
