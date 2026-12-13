import Topo.ArcSurgeryMatchingCorner

/-! The frozen whole-interval matching task, using only the existing
single-arc and disk geometry inputs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideTaskMatching
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide ArcSurgerySideSplit

theorem wholeIntervalMatching_proved (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) : WholeIntervalMatching := by
  intro β w a D hne s c t hsc hct B P
  obtain ⟨B₁, B₂, F, b, hFi, hF0, hFR, d₁, e₁, d₂, e₂,
    hd₁, he₁, hd₂, he₂, hn₁, hn₂⟩ := Prepare.straighten_pair D ht hJ hS hA hne hsc hct B P
  obtain ⟨M⟩ := Corner.matching_of_prefixes D hJ hne hsc hct B₁ B₂ F hFi hF0 hFR b
    d₁ e₁ d₂ e₂ hd₁ he₁ hd₂ he₂ hn₁ hn₂
  exact ⟨⟨B₁, B₂, M⟩⟩

end Topo.MarkedSphere.ArcSurgerySideTaskMatching
