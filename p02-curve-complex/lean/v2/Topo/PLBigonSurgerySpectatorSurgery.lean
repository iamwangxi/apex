import Topo.PLBigonSurgerySpectatorUnmarkedSurgery
import Topo.PLBigonSurgerySpectatorHalfSurgery

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem bigonSurgeryWithSpectators_of_classical (h : ClassicalSurgeryInputs) :
    BigonSurgeryWithSpectators := by
  intro a b hab W ι _ c hcb hcc hac U hU hWU hm
  by_cases hq : W.left 1 ∈ marks
  · exact G2.bigonSurgery_half h hab W hq c hcb hac hU hWU hm
  · exact G2.bigonSurgery_unmarked h a b hab W hq ι c hcb hcc hac U hU hWU hm

end Topo.PLBigonSurgery
