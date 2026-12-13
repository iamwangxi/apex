import Topo.ClassicalInputs

/-! Algebraic and compactness content of the octahedral-vertex shortcut.
No local straightening, chart compatibility, or paper lemma is assumed. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute
open MarkedSphere ClassicalInputs

def octNorm (v : Three) : ℝ := ∑ i : Fin 3, |v i|
def mix (p q : Three) (t : unitInterval) : Three :=
  (1 - (t : ℝ)) • p + (t : ℝ) • q
def vertex0 : Three := markVector 0

theorem octNorm_smul (a : ℝ) (v : Three) (ha : 0 ≤ a) :
    octNorm (a • v) = a * octNorm v := by
  simp only [octNorm, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ha,
    Finset.mul_sum]

theorem vertex0_octNorm : octNorm vertex0 = 1 := by
  norm_num [octNorm, vertex0, markVector, Fin.sum_univ_succ, PiLp.single_apply]

theorem face_mix_octNorm {p q : Three} (h : OctahedralFacePair p q) (t : unitInterval) :
    octNorm (mix p q t) = 1 := by
  obtain ⟨hp, hq, sign, hs, hsp, hsq⟩ := h
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hw : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr ht1
  have hc : ∀ i : Fin 3, |mix p q t i| = (1 - (t : ℝ)) * |p i| + (t : ℝ) * |q i| := by
    intro i
    change |(1 - (t : ℝ)) * p i + (t : ℝ) * q i| = _
    rcases hs i with hh | hh
    · have hp0 : 0 ≤ p i := by have := hsp i; rw [hh, one_mul] at this; exact this
      have hq0 : 0 ≤ q i := by have := hsq i; rw [hh, one_mul] at this; exact this
      rw [abs_of_nonneg hp0, abs_of_nonneg hq0,
        abs_of_nonneg (add_nonneg (mul_nonneg hw hp0) (mul_nonneg ht0 hq0))]
    · have hp0 : p i ≤ 0 := by have := hsp i; rw [hh] at this; linarith
      have hq0 : q i ≤ 0 := by have := hsq i; rw [hh] at this; linarith
      rw [abs_of_nonpos hp0, abs_of_nonpos hq0,
        abs_of_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos hw hp0)
          (mul_nonpos_of_nonneg_of_nonpos ht0 hq0))]
      ring
  simp only [octNorm, hc, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hp, hq]
  ring

theorem face_mix_nonzero {p q : Three} (h : OctahedralFacePair p q) (t : unitInterval) :
    mix p q t ≠ 0 := by
  intro he
  have hn := face_mix_octNorm h t
  rw [he] at hn
  simp [octNorm] at hn

theorem coordinate_le_one {p : Three} (hp : octNorm p = 1) (i : Fin 3) : p i ≤ 1 := by
  have hi : |p i| ≤ octNorm p :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (p j)) (Finset.mem_univ i)
  exact (le_abs_self _).trans (hi.trans_eq hp)

theorem oct_point_vertex0 {p : Three} (hp : octNorm p = 1) (hp0 : p 0 = 1) :
    p = vertex0 := by
  have hs : |p 0| + |p 1| + |p 2| = 1 := by
    simpa [octNorm, Fin.sum_univ_succ, add_assoc] using hp
  rw [hp0] at hs
  norm_num only [abs_one] at hs
  have hp1 : p 1 = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg (p 1), abs_nonneg (p 2)])
  have hp2 : p 2 = 0 := abs_eq_zero.mp (by nlinarith [abs_nonneg (p 1), abs_nonneg (p 2)])
  ext i
  fin_cases i <;> simp [vertex0, markVector, PiLp.single_apply, hp0, hp1, hp2]

/-- A segment in a common triangular face can meet an octahedral vertex
only at one of its endpoints. Degenerate segments are included. -/
theorem face_mix_vertex0 {p q : Three} (h : OctahedralFacePair p q) (t : unitInterval)
    (he : mix p q t = vertex0) : p = vertex0 ∨ q = vertex0 := by
  by_cases ht0 : t = 0
  · subst t
    exact Or.inl (by simpa [mix] using he)
  by_cases ht1 : t = 1
  · subst t
    exact Or.inr (by simpa [mix] using he)
  have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (by
    intro hh; exact ht0 (Subtype.ext hh.symm))
  have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by
    intro hh; exact ht1 (Subtype.ext hh))
  have hp : octNorm p = 1 := h.1
  have hq : octNorm q = 1 := h.2.1
  have hp0 := coordinate_le_one hp 0
  have hq0 := coordinate_le_one hq 0
  have hm : (1 - (t : ℝ)) * p 0 + (t : ℝ) * q 0 = 1 := by
    have hh := congrArg (fun v : Three ↦ v 0) he
    simpa [mix, vertex0, markVector, PiLp.single_apply] using hh
  have hp1 : p 0 = 1 := by
    by_contra hn
    have hl : p 0 < 1 := lt_of_le_of_ne hp0 hn
    have ha := mul_pos (sub_pos.mpr ht1') (sub_pos.mpr hl)
    have hb := mul_nonneg ht0'.le (sub_nonneg.mpr hq0)
    nlinarith
  exact Or.inl (oct_point_vertex0 hp hp1)

def faceParam {p q : Three} (h : OctahedralFacePair p q) (t : unitInterval) : Space :=
  ⟨‖mix p q t‖⁻¹ • mix p q t, by
    have hn := norm_ne_zero_iff.mpr (face_mix_nonzero h t)
    simp [norm_smul, inv_mul_cancel₀ hn]⟩

theorem continuous_faceParam {p q : Three} (h : OctahedralFacePair p q) :
    Continuous (faceParam h) := by
  have hm : Continuous (mix p q) := by unfold mix; fun_prop
  exact ((hm.norm.inv₀ (fun t ↦ norm_ne_zero_iff.mpr (face_mix_nonzero h t))).smul
    hm).subtype_mk _

theorem radialSegment_eq_range {p q : Three} (h : OctahedralFacePair p q) :
    radialSegment p q = Set.range (faceParam h) := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    change ‖mix p q t‖ • x.1 = mix p q t at ht
    have hx := congrArg (fun v : Three ↦ ‖mix p q t‖⁻¹ • v) ht
    have hn := norm_ne_zero_iff.mpr (face_mix_nonzero h t)
    refine ⟨t, Subtype.ext ?_⟩
    have hx' : x.1 = ‖mix p q t‖⁻¹ • mix p q t := by
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using hx
    exact hx'.symm
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    change ‖mix p q t‖ • (‖mix p q t‖⁻¹ • mix p q t) = mix p q t
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (face_mix_nonzero h t)), one_smul]

theorem radialSegment_compact {p q : Three} (h : OctahedralFacePair p q) :
    IsCompact (radialSegment p q) := by
  rw [radialSegment_eq_range h]
  exact isCompact_range (continuous_faceParam h)

theorem radialSegment_vertex0 {p q : Three} (h : OctahedralFacePair p q)
    (hb : mark 0 ∈ radialSegment p q) : p = vertex0 ∨ q = vertex0 := by
  obtain ⟨t, ht⟩ := hb
  change ‖mix p q t‖ • vertex0 = mix p q t at ht
  have hn := congrArg octNorm ht
  rw [octNorm_smul _ _ (norm_nonneg _), vertex0_octNorm, mul_one,
    face_mix_octNorm h t] at hn
  rw [hn, one_smul] at ht
  exact face_mix_vertex0 h t ht.symm

/-- Every nonincident piece of a FINITE octahedral PL presentation can be
excluded by one actual open neighborhood of the vertex. -/
theorem incident_neighborhood (n : ℕ) (p q : Fin n → Three)
    (hpq : ∀ i, OctahedralFacePair (p i) (q i)) :
    ∃ U : Set Space, IsOpen U ∧ mark 0 ∈ U ∧
      (⋃ i, radialSegment (p i) (q i)) ∩ U =
        (⋃ i : {i : Fin n // p i = vertex0 ∨ q i = vertex0},
          radialSegment (p i.1) (q i.1)) ∩ U := by
  let V := ⋃ i : {i : Fin n // ¬ (p i = vertex0 ∨ q i = vertex0)},
    radialSegment (p i.1) (q i.1)
  have hV : IsClosed V := isClosed_iUnion_of_finite (fun i ↦ (radialSegment_compact (hpq i.1)).isClosed)
  refine ⟨Vᶜ, hV.isOpen_compl, ?_, ?_⟩
  · intro hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hb
    exact i.2 (radialSegment_vertex0 (hpq i.1) hi)
  · ext x
    constructor
    · rintro ⟨hx, hxU⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      have hinc : p i = vertex0 ∨ q i = vertex0 := by
        by_contra hn
        exact hxU (Set.mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩)
      exact ⟨Set.mem_iUnion.mpr ⟨⟨i, hinc⟩, hi⟩, hxU⟩
    · rintro ⟨hx, hxU⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact ⟨Set.mem_iUnion.mpr ⟨i.1, hi⟩, hxU⟩

end Topo.BranchRadialNormalizationPLRoute
