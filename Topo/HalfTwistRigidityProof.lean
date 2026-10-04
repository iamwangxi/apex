import Topo.StandardTwistInputs

/-! HR from standard square normal form, curve power rigidity, and the
first-stage two-point disk theorem. Side selection and arc recovery are proved. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere ClassicalInputs TwistClassical

theorem TwoPointDisk.other_marks_count {B Z : Set Space} (D : TwoPointDisk B Z)
    (hcard : 5 ≤ B.ncard) : 3 ≤ (D.sides.side (!D.chosen) ∩ B).ncard := by
  have hcover : (D.sides.side D.chosen ∩ B) ∪ (D.sides.side (!D.chosen) ∩ B) = B := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.2
    · intro hx
      have hxc : x ∈ D.boundaryᶜ := fun hec ↦
        Set.disjoint_left.mp D.boundary_unmarked hec hx
      have hm : x ∈ D.sides.side D.chosen ∪ D.sides.side (!D.chosen) :=
        (sides_union D.sides D.chosen).symm ▸ hxc
      rcases hm with hm | hm
      · exact Or.inl ⟨hm, hx⟩
      · exact Or.inr ⟨hm, hx⟩
  have hle := Set.ncard_union_le (D.sides.side D.chosen ∩ B) (D.sides.side (!D.chosen) ∩ B)
  rw [hcover, D.marks_count] at hle
  omega

theorem TwoPointDisk.essential {B Z : Set Space} (D : TwoPointDisk B Z)
    (hcard : 5 ≤ B.ncard) : PuncturedEssentialCircle B D.boundary := by
  refine ⟨⟨D.circle⟩, D.boundary_unmarked, D.sides, ?_⟩
  intro s
  by_cases hs : s = D.chosen
  · rw [hs, D.marks_count]
  · have he : s = !D.chosen := by cases hc : D.chosen <;> cases s <;> simp_all
    rw [he]
    exact le_trans (by norm_num) (D.other_marks_count hcard)

theorem unit_exponent_nonzero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> norm_num

theorem class_neg_power {B : Set Space} (f : MarkedHomeo B) (n : ℤ) :
    mappingClass B (f ^ (-n)) = (mappingClass B (f ^ n))⁻¹ := by
  rw [zpow_neg, map_inv]

/-- Half-twist rigidity with its arc recovery removed from the inputs. -/
theorem halfTwistRigidity_of_square_power_schoenflies_braid
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    (hSquare : HalfTwistSquareNormalForm) (hPower : NonzeroDehnTwistPowerRigidity) :
    HalfTwistRigidity := by
  intro B hfin hcard Z W f g hF hG hEq
  obtain ⟨F⟩ := hF
  obtain ⟨G⟩ := hG
  obtain ⟨D, T, m, hm, hfm⟩ := hSquare B hfin Z f F
  obtain ⟨E, U, n, hn, hgn⟩ := hSquare B hfin W g G
  have hsq := square_classes_equal_or_inverse (markedHalfTwist F) (markedHalfTwist G) hEq
  have hboundary : AmbientIsotopic B D.boundary E.boundary := by
    rcases hsq with hs | hs
    · apply hPower B hfin D.boundary E.boundary (D.essential hcard) (E.essential hcard)
        T U m n (unit_exponent_nonzero hm) (unit_exponent_nonzero hn)
      exact hfm.symm.trans (hs.trans hgn)
    · apply hPower B hfin D.boundary E.boundary (D.essential hcard) (E.essential hcard)
        T U m (-n) (unit_exponent_nonzero hm) (neg_ne_zero.mpr (unit_exponent_nonzero hn))
      calc
        mappingClass B (T.marked ^ m) = mappingClass B (markedHalfTwist F ^ 2) := hfm.symm
        _ = (mappingClass B (markedHalfTwist G ^ 2))⁻¹ := hs
        _ = (mappingClass B (U.marked ^ n))⁻¹ := congrArg Inv.inv hgn
        _ = mappingClass B (U.marked ^ (-n)) := (class_neg_power U.marked n).symm
  exact arc_recovery_of_boundary_isotopy hS hB hcard D E hboundary

end Topo.TwoPointDiskTwist
