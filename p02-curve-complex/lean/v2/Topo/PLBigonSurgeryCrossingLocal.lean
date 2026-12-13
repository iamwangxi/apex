import Topo.PLBigonSurgeryFinitePL

/-!
# Restricting a genuine crossing chart

The central closed square can be made arbitrarily small. Consequently a
crossing is retained when an arc changes only in a disjoint closed disk.
No general-position or cancellation theorem is used here.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

def shrinkCoord (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : unitInterval) : unitInterval :=
  ⟨1 / 2 + r * ((t : ℝ) - 1 / 2), by
    constructor <;> nlinarith [t.2.1, t.2.2]⟩

theorem shrinkCoord_continuous (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Continuous (shrinkCoord r hr0 hr1) := by
  unfold shrinkCoord
  fun_prop

theorem shrinkCoord_injective {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Function.Injective (shrinkCoord r hr.le hr1) := by
  intro t s h
  apply Subtype.ext
  have he := congrArg Subtype.val h
  dsimp [shrinkCoord] at he
  nlinarith

@[simp] theorem shrinkCoord_mid (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    shrinkCoord r hr0 hr1 mid = mid := by
  apply Subtype.ext
  norm_num [shrinkCoord, mid]

theorem shrinkCoord_distance (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (t : unitInterval) : dist (shrinkCoord r hr0 hr1 t) mid ≤ r / 2 := by
  rw [Subtype.dist_eq, Real.dist_eq]
  apply abs_le.mpr
  dsimp [shrinkCoord, mid]
  constructor <;> nlinarith [t.2.1, t.2.2]

def shrinkSquare (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : Rectangle → Rectangle :=
  fun p ↦ (shrinkCoord r hr0 hr1 p.1, shrinkCoord r hr0 hr1 p.2)

theorem shrinkSquare_continuous (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Continuous (shrinkSquare r hr0 hr1) :=
  ((shrinkCoord_continuous r hr0 hr1).comp continuous_fst).prodMk
    ((shrinkCoord_continuous r hr0 hr1).comp continuous_snd)

theorem shrinkSquare_injective {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Function.Injective (shrinkSquare r hr.le hr1) := by
  intro p q hpq
  exact Prod.ext (shrinkCoord_injective hr hr1 (congrArg Prod.fst hpq))
    (shrinkCoord_injective hr hr1 (congrArg Prod.snd hpq))

/-- A crossing chart admits a central restriction inside any open set
containing its center, with both exact coordinate axes preserved. -/
theorem crossingChart_restrict {a b : Arc} {x : Space} (hx : CrossesAt a b x)
    {U : Set Space} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ c : Rectangle → Space, IsClosedEmbedding c ∧ c (mid, mid) = x ∧
      Set.range c ⊆ U ∧ Disjoint (Set.range c) marks ∧
      a.1 ∩ Set.range c = Set.range (fun t ↦ c (t, mid)) ∧
      b.1 ∩ Set.range c = Set.range (fun t ↦ c (mid, t)) := by
  obtain ⟨c, hc, hc0, hm, ha, hb⟩ := hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hc.continuous)
    (mid, mid) (by simpa only [Set.mem_preimage, hc0] using hxU)
  let r : ℝ := min ε (1 / 2)
  have hr : 0 < r := lt_min hε (by norm_num)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let s := shrinkCoord r hr.le hr1
  let S := shrinkSquare r hr.le hr1
  have hs : Function.Injective s := shrinkCoord_injective hr hr1
  have hs0 : s mid = mid := shrinkCoord_mid r hr.le hr1
  have hcS : IsClosedEmbedding (c ∘ S) := hc.comp
    ((shrinkSquare_continuous r hr.le hr1).isClosedEmbedding
      (shrinkSquare_injective hr hr1))
  have hSU : Set.range (c ∘ S) ⊆ U := by
    rintro y ⟨p, rfl⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt
      ((shrinkCoord_distance r hr.le hr1 p.1).trans_lt (by
        have h := min_le_left ε (1 / 2 : ℝ)
        change min ε (1 / 2) / 2 < ε
        linarith))
      ((shrinkCoord_distance r hr.le hr1 p.2).trans_lt (by
        have h := min_le_left ε (1 / 2 : ℝ)
        change min ε (1 / 2) / 2 < ε
        linarith))
  refine ⟨c ∘ S, hcS, ?_, hSU, hm.mono_left (Set.range_comp_subset_range _ _), ?_, ?_⟩
  · change c (s mid, s mid) = x
    rw [hs0, hc0]
  · ext y
    constructor
    · rintro ⟨hya, p, rfl⟩
      have haxis : c (S p) ∈ Set.range (fun t ↦ c (t, mid)) := by
        rw [← ha]
        exact ⟨hya, Set.mem_range_self _⟩
      obtain ⟨t, ht⟩ := haxis
      have hp : p.2 = mid := hs ((congrArg Prod.snd (hc.injective ht)).symm.trans hs0.symm)
      exact ⟨p.1, by simp [S, shrinkSquare, hp]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨?_, Set.mem_range_self _⟩
      have he : (c ∘ S) (t, mid) ∈ a.1 ∩ Set.range c := by
        rw [ha]
        exact ⟨s t, by simp [S, shrinkSquare, s]⟩
      exact he.1
  · ext y
    constructor
    · rintro ⟨hyb, p, rfl⟩
      have haxis : c (S p) ∈ Set.range (fun t ↦ c (mid, t)) := by
        rw [← hb]
        exact ⟨hyb, Set.mem_range_self _⟩
      obtain ⟨t, ht⟩ := haxis
      have hp : p.1 = mid := hs ((congrArg Prod.fst (hc.injective ht)).symm.trans hs0.symm)
      exact ⟨p.2, by simp [S, shrinkSquare, hp]⟩
    · rintro ⟨t, rfl⟩
      refine ⟨?_, Set.mem_range_self _⟩
      have he : (c ∘ S) (mid, t) ∈ b.1 ∩ Set.range c := by
        rw [hb]
        exact ⟨s t, by simp [S, shrinkSquare, s]⟩
      exact he.1

/-- Changing one representative away from the crossing does not change
the exact local crossing condition. -/
theorem crossesAt_of_eqOn_open {a a' b : Arc} {x : Space}
    (hx : CrossesAt a b x) {U : Set Space} (hU : IsOpen U) (hxU : x ∈ U)
    (heq : a'.1 ∩ U = a.1 ∩ U) : CrossesAt a' b x := by
  obtain ⟨c, hc, hc0, hsub, hm, ha, hb⟩ := crossingChart_restrict hx hU hxU
  refine ⟨c, hc, hc0, hm, ?_, hb⟩
  rw [← ha]
  ext y
  constructor
  · rintro ⟨hy, hr⟩
    exact ⟨((Set.ext_iff.mp heq y).mp ⟨hy, hsub hr⟩).1, hr⟩
  · rintro ⟨hy, hr⟩
    exact ⟨((Set.ext_iff.mp heq y).mpr ⟨hy, hsub hr⟩).1, hr⟩

end Topo.PLBigonSurgery
