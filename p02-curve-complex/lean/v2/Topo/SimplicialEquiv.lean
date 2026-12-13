import Topo.Join
import Topo.IndependentDeletion

/-! Explicit transport along combinatorial isomorphisms. -/
noncomputable section
open Topology Convexity
namespace Topo.Complex
universe u v
variable {V : Type u} {W : Type v}
local instance simplicialEquivDecidableEqV : DecidableEq V := Classical.decEq V
local instance simplicialEquivDecidableEqW : DecidableEq W := Classical.decEq W

/-- A vertex isomorphism on actual vertices. Values at unused ambient vertices
are harmless; inverses are required only on singleton faces. -/
structure SimplicialEquiv (K : Topo.Complex V) (L : Topo.Complex W) where
  toFun : V → W
  invFun : W → V
  map_mem : ∀ s ∈ K.faces, s.image toFun ∈ L.faces
  inv_mem : ∀ s ∈ L.faces, s.image invFun ∈ K.faces
  left_inv : ∀ a, {a} ∈ K.faces → invFun (toFun a) = a
  right_inv : ∀ b, {b} ∈ L.faces → toFun (invFun b) = b

namespace SimplicialEquiv
variable {K : Topo.Complex V} {L : Topo.Complex W} (e : SimplicialEquiv K L)

def realizationHomeomorph : K.Realization ≃ₜ L.Realization := by
  let f := mapRealization e.toFun e.map_mem
  let g := mapRealization e.invFun e.inv_mem
  refine { toEquiv := { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_ }
           continuous_toFun := continuous_mapRealization _ _
           continuous_invFun := continuous_mapRealization _ _ }
  · intro x
    apply Subtype.ext
    change (x.1.map e.toFun).map e.invFun = x.1
    rw [StdSimplex.map_map]
    calc
      _ = x.1.map id := by
        apply StdSimplex.ext
        exact Finsupp.mapDomain_congr (fun a ha ↦ e.left_inv a
          (K.downward (Finset.singleton_subset_iff.mpr ha) x.2))
      _ = x.1 := StdSimplex.map_id x.1
  · intro x
    apply Subtype.ext
    change (x.1.map e.invFun).map e.toFun = x.1
    rw [StdSimplex.map_map]
    calc
      _ = x.1.map id := by
        apply StdSimplex.ext
        exact Finsupp.mapDomain_congr (fun a ha ↦ e.right_inv a
          (L.downward (Finset.singleton_subset_iff.mpr ha) x.2))
      _ = x.1 := StdSimplex.map_id x.1

include e in
theorem contractible [ContractibleSpace L.Realization] : ContractibleSpace K.Realization :=
  (realizationHomeomorph e).contractibleSpace
end SimplicialEquiv

/-- The join-link corollary, ready to consume the surface-geometric identification. -/
def strongDeformationRetract_deletion_of_join_links (K : Topo.Complex V) (S : Set V)
    (h : K.IndependentVertices S) {A B : Type*}
    (X : Topo.Complex A) (Y : Topo.Complex B) [ContractibleSpace X.Realization]
    (e : ∀ a (_hSa : a ∈ S) (ha : {a} ∈ K.faces),
      SimplicialEquiv (K.link a ha) (X.join Y)) :
    StrongDeformationRetract (K.deletion_subset S) := by
  let : ContractibleSpace (X.join Y).Realization := contractible_join X Y
  exact K.strongDeformationRetract_deletion S h (fun a hSa ha ↦ (e a hSa ha).contractible)

end Topo.Complex
