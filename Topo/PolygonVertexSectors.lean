import Topo.PolygonVertexLink

/-! Continuous half-diamond neighborhoods at the eight original corners. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

abbrev CornerTangent := Icc (-1 / 4 : ℝ) (1 / 4)
abbrev CornerDepth := Icc (0 : ℝ) (1 / 4)
def halfDiamond : Set (CornerTangent × CornerDepth) :=
  {p | |p.1.1| + p.2.1 ≤ 1 / 4}

instance halfDiamondCompact : CompactSpace halfDiamond :=
  isCompact_iff_compactSpace.mp ((isClosed_le
    ((continuous_subtype_val.comp continuous_fst).abs.add
      (continuous_subtype_val.comp continuous_snd)) continuous_const).isCompact)

def cornerRadius (p : halfDiamond) : unitInterval := ⟨1 - p.1.2.1, by
  constructor <;> linarith [p.1.2.2.1, p.1.2.2.2]⟩

def cornerPositiveTime (p : halfDiamond) : unitInterval :=
  Set.projIcc 0 1 zero_le_one p.1.1.1

def cornerNegativeTime (p : halfDiamond) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (1 + p.1.1.1)

theorem cornerRadius_pos (p : halfDiamond) : (0 : ℝ) < cornerRadius p := by
  change 0 < 1 - p.1.2.1
  linarith [p.1.2.2.2]

theorem cornerRadius_continuous : Continuous cornerRadius := by
  unfold cornerRadius
  fun_prop

theorem cornerPositiveTime_continuous : Continuous cornerPositiveTime := by
  unfold cornerPositiveTime
  fun_prop

theorem cornerNegativeTime_continuous : Continuous cornerNegativeTime := by
  unfold cornerNegativeTime
  fun_prop

def cornerDiskMap (k : Fin 8) (p : halfDiamond) : Disk :=
  if 0 ≤ p.1.1.1 then
    sectorPoint k (cornerRadius p) (cornerPositiveTime p)
  else sectorPoint (k - 1) (cornerRadius p) (cornerNegativeTime p)

theorem cornerDiskMap_continuous (k : Fin 8) : Continuous (cornerDiskMap k) := by
  apply Continuous.if_le
    ((sectorPoint_continuous k).comp (cornerRadius_continuous.prodMk cornerPositiveTime_continuous))
    ((sectorPoint_continuous (k - 1)).comp
      (cornerRadius_continuous.prodMk cornerNegativeTime_continuous)) continuous_const
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  intro p hp
  change sectorPoint k (cornerRadius p) (cornerPositiveTime p) =
    sectorPoint (k - 1) (cornerRadius p) (cornerNegativeTime p)
  have hu : p.1.1.1 = 0 := hp.symm
  have htpos : cornerPositiveTime p = 0 := by simp [cornerPositiveTime, hu]
  have htneg : cornerNegativeTime p = 1 := by simp [cornerNegativeTime, hu]
  rw [htpos, htneg]
  apply Subtype.ext
  change (cornerRadius p : ℂ) * (edge k 0).1 =
    (cornerRadius p : ℂ) * (edge (k - 1) 1).1
  rw [edge_one, sub_add_cancel]
  rfl

def cornerMap (k : Fin 8) : halfDiamond → Space := projection ∘ cornerDiskMap k

theorem cornerMap_continuous (k : Fin 8) : Continuous (cornerMap k) :=
  projection_continuous.comp (cornerDiskMap_continuous k)

theorem cornerDiskMap_norm (k : Fin 8) (p : halfDiamond) :
    ‖(cornerDiskMap k p).1‖ = 1 - p.1.2.1 := by
  unfold cornerDiskMap
  split_ifs <;> rw [sectorPoint_norm] <;> rfl

theorem cornerDiskMap_of_nonpos (k : Fin 8) (p : halfDiamond) (hp : p.1.1.1 ≤ 0) :
    cornerDiskMap k p = sectorPoint (k - 1) (cornerRadius p) (cornerNegativeTime p) := by
  unfold cornerDiskMap
  split_ifs with h
  · have hu : p.1.1.1 = 0 := le_antisymm hp h
    have htpos : cornerPositiveTime p = 0 := by simp [cornerPositiveTime, hu]
    have htneg : cornerNegativeTime p = 1 := by simp [cornerNegativeTime, hu]
    rw [htpos, htneg]
    apply Subtype.ext
    change (cornerRadius p : ℂ) * (edge k 0).1 = (cornerRadius p : ℂ) * (edge (k - 1) 1).1
    rw [edge_one, sub_add_cancel]
    rfl
  · rfl

theorem cornerDiskMap_complex (k : Fin 8) (p : halfDiamond) :
    (cornerDiskMap k p).1 = (cornerRadius p : ℂ) *
      (Circle.exp (2 * Real.pi * ((k : ℝ) + p.1.1.1) / 8) : ℂ) := by
  unfold cornerDiskMap
  split_ifs with hu
  · have ht : (cornerPositiveTime p : ℝ) = p.1.1.1 := by
      simp only [cornerPositiveTime, Set.coe_projIcc]
      rw [min_eq_right (by linarith [p.1.1.2.2]), max_eq_right hu]
    change (cornerRadius p : ℂ) * (Circle.exp _ : ℂ) = _
    rw [ht]
  · have ht : (cornerNegativeTime p : ℝ) = 1 + p.1.1.1 := by
      simp only [cornerNegativeTime, Set.coe_projIcc]
      rw [min_eq_right (by linarith [lt_of_not_ge hu]),
        max_eq_right (by linarith [p.1.1.2.1])]
    change (cornerRadius p : ℂ) * (Circle.exp _ : ℂ) = _
    rw [ht]
    congr 1
    apply congrArg (fun z : Circle ↦ (z : ℂ))
    by_cases hk : k = 0
    · subst k
      rw [show (0 - 1 : Fin 8) = 7 by decide]
      norm_num
      change Circle.exp (2 * Real.pi * (7 + (1 + p.1.1.1)) / 8) =
        Circle.exp (2 * Real.pi * p.1.1.1 / 8)
      rw [show 2 * Real.pi * (7 + (1 + p.1.1.1)) / 8 =
        2 * Real.pi * p.1.1.1 / 8 + 2 * Real.pi by ring]
      exact Circle.exp_add_two_pi _
    · have hv : (k - 1).val = k.val - 1 := by omega
      have hkval : 1 ≤ k.val := by
        have : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
        omega
      have hc : ((k - 1 : Fin 8) : ℝ) = (k : ℝ) - 1 := by
        simp only [hv, Nat.cast_sub hkval, Nat.cast_one]
      rw [hc]
      congr 1
      ring

theorem corner_exp_unique {k l : Fin 8} {u v : CornerTangent}
    (h : Circle.exp (2 * Real.pi * ((k : ℝ) + u.1) / 8) =
      Circle.exp (2 * Real.pi * ((l : ℝ) + v.1) / 8)) : k = l ∧ u = v := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have he : (k : ℝ) + u.1 = (l : ℝ) + v.1 + (m : ℝ) * 8 := by
    have hz : (2 * Real.pi) * ((k : ℝ) + u.1 - (l : ℝ) - v.1 - (m : ℝ) * 8) = 0 := by
      linear_combination 8 * hm
    have hp : 2 * Real.pi ≠ 0 := ne_of_gt (by positivity)
    have := (mul_eq_zero.mp hz).resolve_left hp
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  have hk7 : (k : ℝ) ≤ 7 := by exact_mod_cast (show k.val ≤ 7 by omega)
  have hl7 : (l : ℝ) ≤ 7 := by exact_mod_cast (show l.val ≤ 7 by omega)
  have hml : (-1 : ℝ) < m := by linarith [u.2.1, v.2.2]
  have hmu : (m : ℝ) < 1 := by linarith [u.2.2, v.2.1]
  have hml' : (-1 : ℤ) < m := by exact_mod_cast hml
  have hmu' : m < (1 : ℤ) := by exact_mod_cast hmu
  have hm0 : m = 0 := by omega
  subst m
  norm_num at he
  have hkl : (k : ℝ) < (l : ℝ) + 1 := by linarith [u.2.1, v.2.2]
  have hlk : (l : ℝ) < (k : ℝ) + 1 := by linarith [u.2.2, v.2.1]
  have hkl' : k.val < l.val + 1 := by exact_mod_cast hkl
  have hlk' : l.val < k.val + 1 := by exact_mod_cast hlk
  have hki : k = l := Fin.ext (by omega)
  subst l
  exact ⟨rfl, Subtype.ext (by linarith)⟩

theorem cornerDiskMap_injective : Function.Injective
    (fun p : Fin 8 × halfDiamond ↦ cornerDiskMap p.1 p.2) := by
  rintro ⟨k, p⟩ ⟨l, q⟩ h
  have hd : p.1.2 = q.1.2 := Subtype.ext (by
    have hn := congrArg (fun z : Disk ↦ ‖z.1‖) h
    rw [cornerDiskMap_norm, cornerDiskMap_norm] at hn
    linarith)
  have hr : cornerRadius p = cornerRadius q := Subtype.ext (by
    change 1 - p.1.2.1 = 1 - q.1.2.1
    rw [hd])
  have he := congrArg (fun z : Disk ↦ z.1) h
  rw [cornerDiskMap_complex, cornerDiskMap_complex, ← hr] at he
  have hexp := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (cornerRadius_pos p))) he
  have hexp' := Circle.coe_injective hexp
  obtain ⟨hkl, ht⟩ := corner_exp_unique hexp'
  exact Prod.ext hkl (Subtype.ext (Prod.ext ht hd))

theorem cornerDiskMap_isClosedEmbedding (k : Fin 8) : IsClosedEmbedding (cornerDiskMap k) :=
  (cornerDiskMap_continuous k).isClosedEmbedding (by
    intro p q h
    exact (Prod.mk.inj (cornerDiskMap_injective (show cornerDiskMap k p = cornerDiskMap k q from h))).2)

def outgoingCornerPoint (s : Icc (0 : ℝ) (1 / 4)) : halfDiamond :=
  ⟨(⟨s.1, by constructor <;> linarith [s.2.1, s.2.2]⟩, ⟨0, by norm_num⟩), by
    change |s.1| + 0 ≤ 1 / 4
    simpa [abs_of_nonneg s.2.1] using s.2.2⟩

def incomingCornerPoint (s : Icc (0 : ℝ) (1 / 4)) : halfDiamond :=
  ⟨(⟨-s.1, by constructor <;> linarith [s.2.1, s.2.2]⟩, ⟨0, by norm_num⟩), by
    change |-s.1| + 0 ≤ 1 / 4
    simpa [abs_of_nonneg s.2.1] using s.2.2⟩

def cornerTime (s : Icc (0 : ℝ) (1 / 4)) : unitInterval :=
  ⟨s.1, s.2.1, by linarith [s.2.2]⟩

theorem cornerMap_outgoing (k : Fin 8) (s : Icc (0 : ℝ) (1 / 4)) :
    cornerMap k (outgoingCornerPoint s) = projection (edge k (cornerTime s)) := by
  have hr : cornerRadius (outgoingCornerPoint s) = 1 :=
    Subtype.ext (by simp [cornerRadius, outgoingCornerPoint])
  have ht : cornerPositiveTime (outgoingCornerPoint s) = cornerTime s := by
    exact Set.projIcc_of_mem _ _
  change projection (if 0 ≤ s.1 then
    sectorPoint k (cornerRadius (outgoingCornerPoint s)) (cornerPositiveTime (outgoingCornerPoint s))
    else sectorPoint (k - 1) (cornerRadius (outgoingCornerPoint s))
      (cornerNegativeTime (outgoingCornerPoint s))) = _
  rw [ite_eq_left s.2.1, hr, sectorPoint_one, ht]

theorem cornerMap_incoming (k : Fin 8) (s : Icc (0 : ℝ) (1 / 4)) :
    cornerMap k (incomingCornerPoint s) =
      projection (edge (k - 1) (unitInterval.symm (cornerTime s))) := by
  unfold cornerMap cornerDiskMap
  have hr : cornerRadius (incomingCornerPoint s) = 1 :=
    Subtype.ext (by simp [cornerRadius, incomingCornerPoint])
  have ht : cornerNegativeTime (incomingCornerPoint s) = unitInterval.symm (cornerTime s) := by
    apply Subtype.ext
    simp only [cornerNegativeTime, incomingCornerPoint]
    rw [Set.coe_projIcc]
    have hs := s.2
    change max 0 (min 1 (1 + -s.1)) = 1 - s.1
    rw [min_eq_right (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
    ring
  change projection (if 0 ≤ -s.1 then _ else _) = _
  split_ifs with h
  · have hs0 : s.1 = 0 := by linarith [s.2.1]
    have ht0 : cornerPositiveTime (incomingCornerPoint s) = 0 := by
      simp [cornerPositiveTime, incomingCornerPoint, hs0]
    rw [hr, ht0, sectorPoint_one]
    have htime : cornerTime s = 0 := Subtype.ext hs0
    rw [htime, unitInterval.symm_zero, edge_one, sub_add_cancel]
    rfl
  · rw [hr, ht, sectorPoint_one]

/-- The actual collar seams follow the single eight-cycle, including its endpoints. -/
theorem cornerMap_seam (i : Fin 8) (s : Icc (0 : ℝ) (1 / 4)) :
    cornerMap (cornerOrder i) (incomingCornerPoint s) =
      cornerMap (cornerOrder (i + 1)) (outgoingCornerPoint s) := by
  rw [cornerMap_incoming, cornerMap_outgoing, ← cornerOrder_next]
  change projection (edge (cornerOrder i - 1) (unitInterval.symm (cornerTime s))) =
    projection (edge (mate (cornerOrder i - 1)) (cornerTime s))
  simpa only [unitInterval.symm_symm] using
    (Paired.projection_eq ⟨cornerOrder i - 1, unitInterval.symm (cornerTime s), rfl, rfl⟩)

end Topo.GenusTwo
