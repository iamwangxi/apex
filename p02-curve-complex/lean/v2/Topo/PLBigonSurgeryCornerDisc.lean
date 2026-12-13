import Topo.PLBigonSurgeryInteriorSetup

/-!
# Round corner discs at a genuine crossing

Step A of the remaining thin-disk construction: around an `a`-`b` crossing there is an
embedded closed round disk, inside any prescribed open set and disjoint from the marks,
in which `a` is exactly the real diameter and `b` exactly the imaginary diameter.
Only the crossing chart, already provided by `FiniteCrossings`, is used.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem roundCrossing_horizontal_iff {a : Arc} {c : Rectangle → Space}
    (hc : IsClosedEmbedding c)
    (ha : a.1 ∩ Set.range c = Set.range (fun t ↦ c (t, mid)))
    (z : GenusTwo.Disk) : roundCrossingChart hc.continuous z ∈ a.1 ↔ z.1.im = 0 := by
  constructor
  · intro hz
    have he : roundCrossingChart hc.continuous z ∈ a.1 ∩ Set.range c :=
      ⟨hz, Set.mem_range_self (roundSquare z)⟩
    rw [ha] at he
    obtain ⟨t, ht⟩ := he
    have hr := congrArg (fun p : Rectangle ↦ (p.2 : ℝ)) (hc.injective ht)
    dsimp [roundSquare, roundSquareCoord, mid, roundCrossingChart] at hr
    linarith
  · exact roundCrossing_horizontal hc.continuous ha

/-- A round corner disk at a crossing, as small as desired. -/
theorem exists_corner_disc {a b : Arc} {x : Space} (hx : CrossesAt a b x)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), Function.Injective F ∧
      F ⟨0, by simp⟩ = x ∧ Set.range F ⊆ O ∧ Disjoint (Set.range F) marks ∧
      (∀ z, F z ∈ a.1 ↔ z.1.im = 0) ∧ (∀ z, F z ∈ b.1 ↔ z.1.re = 0) := by
  obtain ⟨c, hc, hc0, hsub, hm, ha, hb⟩ := crossingChart_restrict hx hO hxO
  refine ⟨roundCrossingChart hc.continuous, hc.injective.comp roundSquare_injective,
    ?_, ?_, ?_, roundCrossing_horizontal_iff hc ha, roundCrossing_vertical_iff hc hb⟩
  · simpa only [roundCrossingChart, ContinuousMap.coe_mk, Function.comp_apply,
      roundSquare_zero] using hc0
  · rintro y ⟨z, rfl⟩
    exact hsub (Set.mem_range_self _)
  · exact hm.mono_left (by
      rintro y ⟨z, rfl⟩
      exact Set.mem_range_self _)

end Topo.PLBigonSurgery
