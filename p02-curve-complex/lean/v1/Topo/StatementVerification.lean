import Statements
import Topo.FareyLinkRetraction
import Topo.PuncturedDiskClassification
import Topo.BudgetTheorem

/-! Discharge the independent statements using the project proofs. -/
noncomputable section
namespace CurveCoreVerification
open CurveCoreStatement
universe u v

def toProject {V : Type u} (K : Complex V) : Topo.Complex V :=
  ⟨K.faces, K.empty_mem, K.downward⟩

theorem independentDeletion_verified : IndependentDeletion.{u} := by
  intro V K S hi hc
  let D := (toProject K).strongDeformationRetract_deletion S hi hc
  exact ⟨D.homotopy, D.continuous, D.at_zero, D.at_one,
    fun x t hx ↦ D.fixed_of_mem x hx t⟩

theorem joinContractible_verified : JoinContractible.{u,v} := by
  intro V W K L hc
  let : ContractibleSpace (toProject K).Realization := hc
  exact Topo.Complex.contractible_join (toProject K) (toProject L)

theorem fareyContractible_verified : FareyContractible := Topo.Farey.contractible

theorem puncturedDiskClassification_verified : PuncturedDiskClassification :=
  ⟨Topo.DiskArc.Geometry.diskWindingPath, fun _ _ ↦ rfl,
    Topo.DiskArc.Geometry.puncturedDisk_classes_injective,
    Topo.DiskArc.Geometry.puncturedDisk_classes_surjective⟩

theorem ribbonBudget_verified : RibbonBudget := by
  intro E F _ _ _ _ _ M hp hl hb
  exact M.budget hp hl hb

end CurveCoreVerification
