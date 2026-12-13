import Topo.CappedTorusSquareCoordinates

/-! Injectivity of the circular-disk to square coordinates. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

theorem edge_of_squareEdge_eq {k l : Fin 4} {t s : unitInterval}
    (h : squareEdge k t = squareEdge l s) : edge k t = edge l s := by
  obtain ⟨he₁, he₂⟩ := Prod.ext_iff.mp h
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hs0 := s.2.1
  have hs1 := s.2.2
  apply Subtype.ext
  apply congrArg (fun z : Circle ↦ (z : ℂ))
  apply (quadrilateral_exp_eq (by
    have hk : (k : ℝ) ≤ 3 := by exact_mod_cast (show k.val ≤ 3 by omega)
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) ht0
    · linarith) (by
    have hl : (l : ℝ) ≤ 3 := by exact_mod_cast (show l.val ≤ 3 by omega)
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) hs0
    · linarith)).mpr
  fin_cases k <;> fin_cases l
  all_goals dsimp [squareEdge] at he₁ he₂ ⊢
  all_goals simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at *
  all_goals first
    | left; linarith
    | right; left; constructor <;> linarith
    | right; right; constructor <;> linarith
    | exfalso; linarith

theorem radial_coordinate_bound (r : unitInterval) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |(1 / 2 + (r : ℝ) * (x - 1 / 2)) - 1 / 2| ≤ r / 2 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg r.2.1]
  have hb : |x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  calc
    (r : ℝ) * |x - 1 / 2| ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left hb r.2.1
    _ = r / 2 := by ring

theorem squarePlot_radius (k : Fin 4) (r t : unitInterval) :
    max |(squarePlot k r t).1 - 1 / 2| |(squarePlot k r t).2 - 1 / 2| = r / 2 := by
  have hx := radial_coordinate_bound r (squareEdge_mem k t).1
  have hy := radial_coordinate_bound r (squareEdge_mem k t).2
  have hr : 0 ≤ (r : ℝ) / 2 := div_nonneg r.2.1 (by norm_num)
  fin_cases k <;> dsimp [squarePlot, squareEdge] at hx hy ⊢
  · have he : |(1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2| = r / 2 := by
      change |(1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2| = (r : ℝ) / 2
      rw [show (1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2 = (r : ℝ) / 2 by ring,
        abs_of_nonneg hr]
    rw [he]
    exact max_eq_right hx
  · have he : |(1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2| = r / 2 := by
      change |(1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2| = (r : ℝ) / 2
      rw [show (1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2 = -((r : ℝ) / 2) by ring,
        abs_neg, abs_of_nonneg hr]
    rw [he]
    exact max_eq_left hy
  · have he : |(1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2| = r / 2 := by
      change |(1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2| = (r : ℝ) / 2
      rw [show (1 / 2 : ℝ) + (r : ℝ) * (0 - 1 / 2) - 1 / 2 = -((r : ℝ) / 2) by ring,
        abs_neg, abs_of_nonneg hr]
    rw [he]
    exact max_eq_right hx
  · have he : |(1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2| = r / 2 := by
      change |(1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2| = (r : ℝ) / 2
      rw [show (1 / 2 : ℝ) + (r : ℝ) * (1 - 1 / 2) - 1 / 2 = (r : ℝ) / 2 by ring,
        abs_of_nonneg hr]
    rw [he]
    exact max_eq_left hy

theorem sectorDisk_of_sectorSquare_eq {p q : SectorParameters}
    (h : sectorSquare p = sectorSquare q) : sectorDisk p = sectorDisk q := by
  rcases p with ⟨k, r, t⟩
  rcases q with ⟨l, s, u⟩
  have he : squarePlot k r t = squarePlot l s u :=
    congrArg (fun z : Square ↦ (z.1.1, z.2.1)) h
  have hn := congrArg (fun z : ℝ × ℝ ↦ max |z.1 - 1 / 2| |z.2 - 1 / 2|) he
  rw [squarePlot_radius, squarePlot_radius] at hn
  have hrs : r = s := Subtype.ext (by linarith)
  subst s
  by_cases hr : r = 0
  · subst r
    apply Subtype.ext
    simp [sectorDisk]
  · have hrp : (0 : ℝ) < r := lt_of_le_of_ne r.2.1
      (fun h0 ↦ hr (Subtype.ext h0.symm))
    have hb : squareEdge k t = squareEdge l u := by
      have he₁ := congrArg Prod.fst he
      have he₂ := congrArg Prod.snd he
      dsimp only [squarePlot] at he₁ he₂
      apply Prod.ext <;> nlinarith
    have hedge := edge_of_squareEdge_eq hb
    apply Subtype.ext
    change (r : ℂ) * (edge k t).1 = (r : ℂ) * (edge l u).1
    rw [hedge]

theorem diskToSquare_injective : Function.Injective diskToSquare := by
  intro x y h
  obtain ⟨p, rfl⟩ := sectorDisk_surjective x
  obtain ⟨q, rfl⟩ := sectorDisk_surjective y
  rw [diskToSquare_sectorDisk, diskToSquare_sectorDisk] at h
  exact sectorDisk_of_sectorSquare_eq h

end Topo.CappedTorusModel.CappedPolygon
