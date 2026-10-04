import Topo.SimplicialEquiv
import Topo.FareyContractible

/-! The exact Farey-link specialization of the abstract deletion theorem. -/
noncomputable section
open Topology Convexity
namespace Topo.Complex
universe u
variable {V : Type u}

theorem contractible_farey_join :
    ContractibleSpace (Topo.Farey.complex.join Topo.Farey.complex).Realization := by
  let : ContractibleSpace Topo.Farey.complex.Realization := Topo.Farey.contractible
  exact contractible_join _ _

/-- Theorem 6.8 with its remaining surface geometry exposed as two inputs. -/
def theorem68 (K : Topo.Complex V) (Sep : Set V)
    (hsep : K.IndependentVertices Sep)
    (hlink : ∀ a (_hSa : a ∈ Sep) (ha : {a} ∈ K.faces),
      SimplicialEquiv (K.link a ha) (Topo.Farey.complex.join Topo.Farey.complex)) :
    StrongDeformationRetract (K.deletion_subset Sep) := by
  let : ContractibleSpace Topo.Farey.complex.Realization := Topo.Farey.contractible
  exact strongDeformationRetract_deletion_of_join_links K Sep hsep _ _ hlink

end Topo.Complex
