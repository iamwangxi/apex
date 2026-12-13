import Topo.PLBigonSurgeryCornerOpposite

/-!
# The corner structure of an empty bigon

At each corner of the bigon, in a round corner disk where `a` and `b` are the axes, the bigon
disk occupies exactly one closed quadrant; the left side `L` and the right side `R` are the two
half axes bounding it.  This is the complete local picture at a crossing of the empty bigon
disk, derived from Jordan--Schoenflies only.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- A sign `±1` for a nonzero real number. -/
def sgn1 (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem sgn1_cases (x : ℝ) : sgn1 x = 1 ∨ sgn1 x = -1 := by
  unfold sgn1
  split_ifs <;> simp

theorem sgn1_mul_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * sgn1 x := by
  unfold sgn1
  split_ifs with h
  · simpa using h
  · have : x < 0 := lt_of_le_of_ne (not_lt.mp h) hx
    nlinarith

theorem corner_structure (hJ : JordanSchoenflies) {a b : Arc} (hab : FiniteCrossings a b)
    (W : EmptyBigon a b) {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hFa : ∀ z, F z ∈ a.1 ↔ z.1.im = 0) (hFb : ∀ z, F z ∈ b.1 ↔ z.1.re = 0)
    (hend : F ⟨0, by simp⟩ = W.left 0 ∨ F ⟨0, by simp⟩ = W.left 1) :
    ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧ ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
      (F z ∈ W.carrier ↔ 0 ≤ z.1.re * s ∧ 0 ≤ z.1.im * t) ∧
      (F z ∈ Set.range W.left ↔ z.1.im = 0 ∧ 0 ≤ z.1.re * s) ∧
      (F z ∈ Set.range W.right ↔ z.1.re = 0 ∧ 0 ≤ z.1.im * t) := by
  have hF0 : F ⟨0, by simp⟩ ∈ frontier W.carrier := by
    rw [W.boundary]
    rcases hend with h | h
    · exact Or.inl ⟨0, h.symm⟩
    · exact Or.inl ⟨1, h.symm⟩
  -- existence of an interior sector
  obtain ⟨w, hwn, hre, him, hwi⟩ := corner_quadrant_exists hJ W hFi hFa hFb hF0
  have hwsec : w ∈ sector (sgn1 w.1.re) (sgn1 w.1.im) :=
    ⟨hwn, sgn1_mul_pos hre, sgn1_mul_pos him⟩
  have hgood : ∀ w' ∈ sector (sgn1 w.1.re) (sgn1 w.1.im), F w' ∈ W.carrier :=
    fun w' hw' ↦ (sector_constant W hFa hFb hwsec hw').mp (interior_subset hwi)
  set s := sgn1 w.1.re with hs
  set t := sgn1 w.1.im with ht
  have hs1 : s = 1 ∨ s = -1 := sgn1_cases _
  have ht1 : t = 1 ∨ t = -1 := sgn1_cases _
  have hs0 : s ≠ 0 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  have ht0 : t ≠ 0 := by rcases ht1 with h | h <;> rw [h] <;> norm_num
  -- uniqueness of the interior sector
  have huniq : ∀ s' t' : ℝ, (s' = 1 ∨ s' = -1) → (t' = 1 ∨ t' = -1) →
      (∀ w' ∈ sector s' t', F w' ∈ W.carrier) → s' = s ∧ t' = t := by
    intro s' t' hs' ht' hg
    have hss : s' = s ∨ s' = -s := by
      rcases hs1 with h | h <;> rcases hs' with h' | h' <;> rw [h, h'] <;> norm_num
    have htt : t' = t ∨ t' = -t := by
      rcases ht1 with h | h <;> rcases ht' with h' | h' <;> rw [h, h'] <;> norm_num
    rcases hss with rfl | rfl <;> rcases htt with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact (not_adjacent_across_a hJ hab W hFi hFa hs1 ht1 hgood hg).elim
    · exact (not_adjacent_across_b hJ hab W hFi hFb hs1 ht1 hgood hg).elim
    · exact (not_opposite hJ hab W hFi hFa hs1 ht1 hgood hg hend).elim
  -- identification of the preimage of the bigon disk
  have hW : ∀ z : GenusTwo.Disk, ‖z.1‖ < 1 →
      (F z ∈ W.carrier ↔ 0 ≤ z.1.re * s ∧ 0 ≤ z.1.im * t) := by
    intro z hz
    constructor
    · intro hFz
      have hcl : F z ∈ closure (interior W.carrier) := by
        rw [diskPatch_regular W.patch]
        exact hFz
      constructor
      · by_contra hneg
        have hneg' : z.1.re * s < 0 := not_le.mp hneg
        let H : Set GenusTwo.Disk := {v | ‖v.1‖ < 1 ∧ v.1.re * s < 0}
        have hHo : IsOpen H := by
          have : H = {v : GenusTwo.Disk | ‖v.1‖ < 1} ∩ {v : GenusTwo.Disk | v.1.re * s < 0} :=
            rfl
          rw [this]
          exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
            (isOpen_lt ((Complex.continuous_re.comp continuous_subtype_val).mul continuous_const)
              continuous_const)
        have hopen : IsOpen (F '' H) := corner_image_open hJ hFi hHo (fun v hv ↦ hv.1)
        obtain ⟨y, ⟨v, hvH, rfl⟩, hyI⟩ :=
          mem_closure_iff.mp hcl (F '' H) hopen ⟨z, ⟨hz, hneg'⟩, rfl⟩
        have hvre : v.1.re ≠ 0 := fun h ↦
          Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inr ((hFb v).mpr h)))
        have hvim : v.1.im ≠ 0 := fun h ↦
          Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inl ((hFa v).mpr h)))
        have hvsec : v ∈ sector (-s) (sgn1 v.1.im) :=
          ⟨hvH.1, by rw [mul_neg]; linarith [hvH.2], sgn1_mul_pos hvim⟩
        have hg : ∀ w' ∈ sector (-s) (sgn1 v.1.im), F w' ∈ W.carrier :=
          fun w' hw' ↦ (sector_constant W hFa hFb hvsec hw').mp (interior_subset hyI)
        have hs'' : -s = 1 ∨ -s = -1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
        have := (huniq (-s) (sgn1 v.1.im) hs'' (sgn1_cases _) hg).1
        apply hs0
        linarith
      · by_contra hneg
        have hneg' : z.1.im * t < 0 := not_le.mp hneg
        let H : Set GenusTwo.Disk := {v | ‖v.1‖ < 1 ∧ v.1.im * t < 0}
        have hHo : IsOpen H := by
          have : H = {v : GenusTwo.Disk | ‖v.1‖ < 1} ∩ {v : GenusTwo.Disk | v.1.im * t < 0} :=
            rfl
          rw [this]
          exact (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
            (isOpen_lt ((Complex.continuous_im.comp continuous_subtype_val).mul continuous_const)
              continuous_const)
        have hopen : IsOpen (F '' H) := corner_image_open hJ hFi hHo (fun v hv ↦ hv.1)
        obtain ⟨y, ⟨v, hvH, rfl⟩, hyI⟩ :=
          mem_closure_iff.mp hcl (F '' H) hopen ⟨z, ⟨hz, hneg'⟩, rfl⟩
        have hvre : v.1.re ≠ 0 := fun h ↦
          Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inr ((hFb v).mpr h)))
        have hvim : v.1.im ≠ 0 := fun h ↦
          Set.disjoint_left.mp W.empty_inside hyI (Or.inl (Or.inl ((hFa v).mpr h)))
        have hvsec : v ∈ sector (sgn1 v.1.re) (-t) :=
          ⟨hvH.1, sgn1_mul_pos hvre, by rw [mul_neg]; linarith [hvH.2]⟩
        have hg : ∀ w' ∈ sector (sgn1 v.1.re) (-t), F w' ∈ W.carrier :=
          fun w' hw' ↦ (sector_constant W hFa hFb hvsec hw').mp (interior_subset hyI)
        have ht'' : -t = 1 ∨ -t = -1 := by rcases ht1 with h | h <;> rw [h] <;> norm_num
        have := (huniq (sgn1 v.1.re) (-t) (sgn1_cases _) ht'' hg).2
        apply ht0
        linarith
    · rintro ⟨h1, h2⟩
      exact image_closedSector_subset W hs0 ht0 hgood hz h1 h2
  refine ⟨s, t, hs1, ht1, fun z hz ↦ ⟨hW z hz, ?_, ?_⟩⟩
  · rw [← a_inter_carrier hJ hab W]
    constructor
    · rintro ⟨hA, hWz⟩
      have him0 := (hFa z).mp hA
      exact ⟨him0, ((hW z hz).mp hWz).1⟩
    · rintro ⟨him0, h1⟩
      exact ⟨(hFa z).mpr him0, (hW z hz).mpr ⟨h1, by rw [him0, zero_mul]⟩⟩
  · rw [← b_inter_carrier hJ hab W]
    constructor
    · rintro ⟨hB, hWz⟩
      have hre0 := (hFb z).mp hB
      exact ⟨hre0, ((hW z hz).mp hWz).2⟩
    · rintro ⟨hre0, h2⟩
      exact ⟨(hFb z).mpr hre0, (hW z hz).mpr ⟨by rw [hre0, zero_mul], h2⟩⟩

end Topo.PLBigonSurgery
