import Topo.ArcSurgerySideSplitReduction
import Topo.ArcSurgerySideTaskMatching
import Topo.ArcSurgerySideTaskBoundary
import Topo.ArcSurgerySideTaskInitial

/-! Specification A of the Hatcher split, `NonloopDiskSide`, from the proved
reduction to the whole-interval matching, initial crossing prefix and old-arc
boundary specifications, each of which is proved from existing classical and
disk inputs. -/

noncomputable section

namespace Topo.MarkedSphere.SurgerySpecifications
open ClassicalInputs Topo.PLBigonSurgery

theorem nonloopdiskside_proved (hT : RelativeTameness) (hJ : JordanSchoenflies)
    (hN : ArcNonseparation) (hPS : ProperDiskArcSchoenflies) (hA : DiskAlexander) :
    NonloopDiskSide :=
  ArcSurgerySideSplit.Reduction.nonloopDiskSide_of_specs hJ
    (ArcSurgerySideTaskMatching.wholeIntervalMatching_proved hT hJ hPS hA)
    (ArcSurgerySideSplit.initialCrossingPrefix_proved hT hJ hPS hA)
    (ArcSurgerySideSplit.oldArcBoundary_proved hT hN hJ)

end Topo.MarkedSphere.SurgerySpecifications
