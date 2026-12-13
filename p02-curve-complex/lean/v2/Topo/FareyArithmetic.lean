import Topo.Farey

/-! Euclidean parent construction for a positive Farey vertex. -/
noncomputable section
namespace Topo.Farey

theorem primitive_iff_gcd (v : Vec) : Primitive v ↔ Int.gcd v.1 v.2 = 1 := by
  constructor
  · rintro ⟨w, hw⟩
    have hd : Int.gcd v.1 v.2 ∣ 1 := (Int.gcd_dvd_iff).mpr
      ⟨w.2, -w.1, by simpa [det, sub_eq_add_neg] using hw.symm⟩
    exact Nat.dvd_one.mp hd
  · intro h
    have hd : Int.gcd v.1 v.2 ∣ 1 := by simp [h]
    obtain ⟨s, r, hs⟩ := Int.gcd_dvd_iff.mp hd
    exact ⟨(-r, s), by simpa [det] using hs.symm⟩

/-- The two parents of a positive slope, expressed before choosing normalized vertices.
Their coordinates are nonnegative, their determinant is one, and their sum is the child. -/
theorem positive_parents {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hv : Primitive (p, q)) :
    ∃ r s : ℤ, 0 ≤ r ∧ 0 ≤ s ∧ r ≤ p ∧ s ≤ q ∧
      0 < r + s ∧ r + s < p + q ∧ p * s - q * r = 1 := by
  by_cases hq1 : q = 1
  · subst q
    exact ⟨p - 1, 1, by omega, by omega, by omega, by omega, by omega, by omega, by ring⟩
  · obtain ⟨⟨x, y⟩, hxy⟩ := hv
    change p * y - q * x = 1 at hxy
    let s := y % q
    let r := x - p * (y / q)
    have hs0 : 0 ≤ s := Int.emod_nonneg _ (ne_of_gt hq)
    have hsq : s < q := Int.emod_lt_of_pos _ hq
    have hd : p * s - q * r = 1 := by
      have hy := Int.emod_add_ediv_mul y q
      dsimp [r, s]
      nlinarith
    have hs : 0 < s := by
      by_contra hn
      have hsZ : s = 0 := by omega
      rw [hsZ] at hd
      by_cases hr : 0 ≤ r
      · nlinarith
      · have hr1 : r ≤ -1 := by omega
        have hq2 : 2 ≤ q := by omega
        nlinarith
    have hr : 0 ≤ r := by
      by_contra hn
      have hr1 : r ≤ -1 := by omega
      have hp1 : 1 ≤ p := by omega
      have hs1 : 1 ≤ s := by omega
      have hps : 1 ≤ p * s := by nlinarith
      nlinarith
    have hrp : r < p := by
      have hps : p * s < p * q := mul_lt_mul_of_pos_left hsq hp
      nlinarith
    exact ⟨r, s, hr, hs0, le_of_lt hrp, le_of_lt hsq, by omega, by omega, hd⟩

theorem small_neighbor {p q r s x y : ℤ}
    (hpq : 0 < p + q) (hrs : 0 < r + s) (hlt : r + s < p + q)
    (hd : p * s - q * r = 1) (hw0 : 0 < x + y) (hwlt : x + y < p + q)
    (hw : p * y - q * x = 1 ∨ p * y - q * x = -1) :
    (x = r ∧ y = s) ∨ (x = p - r ∧ y = q - s) := by
  let A := x * s - y * r
  let B := (p - r) * y - (q - s) * x
  have hx : x = A * (p - r) + B * r := by
    dsimp [A, B]
    linear_combination -x * hd
  have hy : y = A * (q - s) + B * s := by
    dsimp [A, B]
    linear_combination -y * hd
  have hsum : x + y = A * (p + q) + (B - A) * (r + s) := by linear_combination hx + hy
  have hdiff : B - A = p * y - q * x := by dsimp [A, B]; ring
  rcases hw with hw | hw
  · have hBA : B = A + 1 := by omega
    have hA : A = 0 := by
      rw [hdiff, hw] at hsum
      by_contra hn
      by_cases hA0 : A < 0
      · have hA1 : A ≤ -1 := by omega
        nlinarith
      · have hA1 : 1 ≤ A := by omega
        nlinarith
    left
    simp_all
  · have hBA : B = A - 1 := by omega
    have hA : A = 1 := by
      rw [hdiff, hw] at hsum
      by_contra hn
      by_cases hA0 : A < 1
      · have hA1 : A ≤ 0 := by omega
        nlinarith
      · have hA1 : 2 ≤ A := by omega
        nlinarith
    right
    simp_all

theorem adjacent_positive_numerator {v w : Vertex} (hp : 0 < v.1.1)
    (hq : 0 < v.1.2) (hw : Adjacent v w) : 0 ≤ w.1.1 := by
  have hwq := w.2.2.1
  by_contra hn
  have hwp : w.1.1 ≤ -1 := by omega
  have hwpq : 0 < w.1.2 := by
    have hz := w.2.2.2
    by_contra hnq
    have : w.1.2 = 0 := by omega
    have := hz this
    omega
  have h1 : 1 ≤ v.1.1 := by omega
  have h2 : 1 ≤ v.1.2 := by omega
  have h3 : 1 ≤ w.1.2 := by omega
  rcases (adjacent_iff v w).mp hw with he | he <;> dsimp [det] at he <;> nlinarith

def mirror (v : Vertex) : Vertex :=
  if hq : v.1.2 = 0 then v else
    ⟨(-v.1.1, v.1.2), ⟨by
      obtain ⟨⟨r, s⟩, hs⟩ := v.2.1
      exact ⟨(r, -s), by simpa [det] using hs⟩,
      v.2.2.1, fun h ↦ (hq h).elim⟩⟩

@[simp] theorem mirror_mirror (v : Vertex) : mirror (mirror v) = v := by
  by_cases hq : v.1.2 = 0
  · simp [mirror, hq]
  · apply Subtype.ext
    simp [mirror, hq]

@[simp] theorem height_mirror (v : Vertex) : height (mirror v) = height v := by
  by_cases hq : v.1.2 = 0 <;> simp [height, mirror, hq]

@[simp] theorem adjacent_mirror_iff (v w : Vertex) :
    Adjacent (mirror v) (mirror w) ↔ Adjacent v w := by
  by_cases hv : v.1.2 = 0 <;> by_cases hw : w.1.2 = 0
  · simp [mirror, hv, hw]
  · have hp := v.2.2.2 hv
    simp [Adjacent, mirror, hv, hw, det, hp]
  · have hp := w.2.2.2 hw
    simp [Adjacent, mirror, hv, hw, det, hp]
  · have he : det (mirror v).1 (mirror w).1 = -det v.1 w.1 := by
      simp [mirror, hv, hw, det]
      ring
    simp [Adjacent, he]

theorem height_pos (v : Vertex) : 0 < height v := by
  by_contra hn
  have hz : v.1.1 = 0 ∧ v.1.2 = 0 := by
    have hh : v.1.1.natAbs = 0 ∧ v.1.2.natAbs = 0 := by dsimp [height] at hn; omega
    simpa using hh
  have hp := v.2.2.2 hz.2
  omega

theorem numerator_denominator_pos_of_height {v : Vertex} (hv : 1 < height v) :
    v.1.1 ≠ 0 ∧ 0 < v.1.2 := by
  have hq := v.2.2.1
  have hprim := (primitive_iff_gcd v.1).mp v.2.1
  constructor
  · intro hp
    have : v.1.2.natAbs = 1 := by simpa [hp] using hprim
    simp [height, hp, this] at hv
  · by_contra hn
    have hz : v.1.2 = 0 := by omega
    have hp := v.2.2.2 hz
    simp [height, hp, hz] at hv

theorem height_eq_sum {v : Vertex} (hp : 0 ≤ v.1.1) :
    (height v : ℤ) = v.1.1 + v.1.2 := by
  simp only [height, Nat.cast_add, Int.natCast_natAbs]
  rw [abs_of_nonneg hp, abs_of_nonneg v.2.2.1]

theorem positive_vertex_parents (v : Vertex) (hp : 0 < v.1.1) (hq : 0 < v.1.2) :
    ∃ a b : Vertex, a ≠ b ∧ Adjacent a b ∧ height a < height v ∧ height b < height v ∧
      Adjacent v a ∧ Adjacent v b ∧
      ∀ w : Vertex, height w < height v → Adjacent v w → w = a ∨ w = b := by
  obtain ⟨r, s, hr, hs, hrp, hsq, hrs, hlt, hd⟩ := positive_parents hp hq v.2.1
  have hspos : 0 < s := by
    by_contra hn
    have hz : s = 0 := by omega
    rw [hz] at hd
    nlinarith
  have had : det (v.1.1 - r, v.1.2 - s) (r, s) = 1 := by
    dsimp [det]
    linarith [hd]
  have haNorm : Normalized (v.1.1 - r, v.1.2 - s) := by
    refine ⟨by dsimp; omega, ?_⟩
    intro hz
    dsimp at hz ⊢
    have hqe : v.1.2 = s := by omega
    have hh : v.1.2 * (v.1.1 - r) = 1 := by nlinarith [hd]
    have hq1 : 1 ≤ v.1.2 := by omega
    by_contra hn
    have hpr : v.1.1 - r = 0 ∨ 2 ≤ v.1.1 - r := by omega
    rcases hpr with hpr | hpr
    · rw [hpr] at hh; norm_num at hh
    · nlinarith
  let a : Vertex := ⟨(v.1.1 - r, v.1.2 - s), ⟨⟨(r, s), had⟩, haNorm⟩⟩
  let b : Vertex := ⟨(r, s), ⟨⟨(-(v.1.1 - r), -(v.1.2 - s)), by
    dsimp [det]; linarith [hd]⟩, hs, fun hz ↦ by dsimp at hz; omega⟩⟩
  have hab : Adjacent a b := (adjacent_iff a b).mpr (Or.inl had)
  have hav : (height a : ℤ) = v.1.1 + v.1.2 - (r + s) := by
    rw [height_eq_sum (v := a) (by dsimp [a]; omega)]
    dsimp [a]; ring
  have hbv : (height b : ℤ) = r + s := height_eq_sum (v := b) hr
  have hvv : (height v : ℤ) = v.1.1 + v.1.2 := height_eq_sum (le_of_lt hp)
  have haV : height a < height v := by exact_mod_cast (show (height a : ℤ) < height v by omega)
  have hbV : height b < height v := by exact_mod_cast (show (height b : ℤ) < height v by omega)
  have hva : Adjacent v a := (adjacent_iff v a).mpr (Or.inr (by dsimp [det, a]; linarith [hd]))
  have hvb : Adjacent v b := (adjacent_iff v b).mpr (Or.inl hd)
  refine ⟨a, b, fun he ↦ adjacent_irrefl a (he ▸ hab), hab, haV, hbV, hva, hvb, ?_⟩
  intro w hw hwv
  have hwp := adjacent_positive_numerator hp hq hwv
  have hww := height_eq_sum hwp
  have hw0 : 0 < w.1.1 + w.1.2 := by
    have hh : (0 : ℤ) < height w := by exact_mod_cast height_pos w
    omega
  have hwlt : w.1.1 + w.1.2 < v.1.1 + v.1.2 := by
    have hh : (height w : ℤ) < height v := by exact_mod_cast hw
    omega
  rcases small_neighbor (by omega) hrs hlt hd hw0 hwlt ((adjacent_iff v w).mp hwv) with h | h
  · exact Or.inr (Subtype.ext (Prod.ext h.1 h.2))
  · exact Or.inl (Subtype.ext (Prod.ext h.1 h.2))

theorem vertex_parents (v : Vertex) (hv : 1 < height v) :
    ∃ a b : Vertex, a ≠ b ∧ Adjacent a b ∧ height a < height v ∧ height b < height v ∧
      Adjacent v a ∧ Adjacent v b ∧
      ∀ w : Vertex, height w < height v → Adjacent v w → w = a ∨ w = b := by
  obtain ⟨hp0, hq⟩ := numerator_denominator_pos_of_height hv
  by_cases hp : 0 < v.1.1
  · exact positive_vertex_parents v hp hq
  · have hmp : 0 < (mirror v).1.1 := by
      simp [mirror, ne_of_gt hq]
      omega
    have hmq : 0 < (mirror v).1.2 := by simpa [mirror, ne_of_gt hq] using hq
    obtain ⟨a, b, hab, hadj, ha, hb, hva, hvb, hparents⟩ :=
      positive_vertex_parents (mirror v) hmp hmq
    refine ⟨mirror a, mirror b, ?_, by simpa using hadj, by simpa using ha,
      by simpa using hb, ?_, ?_, ?_⟩
    · intro he
      have hh := congrArg mirror he
      exact hab (by simpa using hh)
    · simpa using (adjacent_mirror_iff (mirror v) a).mpr hva
    · simpa using (adjacent_mirror_iff (mirror v) b).mpr hvb
    · intro w hw hAdj
      rcases hparents (mirror w) (by simpa using hw)
          ((adjacent_mirror_iff v w).mpr hAdj) with he | he
      · exact Or.inl (by simpa using congrArg mirror he)
      · exact Or.inr (by simpa using congrArg mirror he)

theorem positive_no_same_height {v w : Vertex} (hp : 0 < v.1.1)
    (hq : 0 < v.1.2) (hv : 1 < height v) (he : height w = height v) :
    ¬ Adjacent v w := by
  intro hAdj
  have hwp := adjacent_positive_numerator hp hq hAdj
  have hvs := height_eq_sum (le_of_lt hp)
  have hws := height_eq_sum hwp
  have heZ : (height w : ℤ) = height v := by exact_mod_cast he
  have hN : (2 : ℤ) ≤ height v := by exact_mod_cast hv
  have hd : det v.1 w.1 = (height v : ℤ) * (w.1.2 - v.1.2) := by
    dsimp [det]
    nlinarith [hvs, hws, heZ]
  rcases (adjacent_iff v w).mp hAdj with hdet | hdet
  · rw [hd] at hdet
    by_cases hz : w.1.2 - v.1.2 = 0
    · rw [hz] at hdet; norm_num at hdet
    · have hcases : w.1.2 - v.1.2 ≤ -1 ∨ 1 ≤ w.1.2 - v.1.2 := by omega
      rcases hcases with hcases | hcases <;> nlinarith
  · rw [hd] at hdet
    by_cases hz : w.1.2 - v.1.2 = 0
    · rw [hz] at hdet; norm_num at hdet
    · have hcases : w.1.2 - v.1.2 ≤ -1 ∨ 1 ≤ w.1.2 - v.1.2 := by omega
      rcases hcases with hcases | hcases <;> nlinarith

theorem no_same_height {v w : Vertex} (hv : 1 < height v) (he : height w = height v) :
    ¬ Adjacent v w := by
  obtain ⟨hp0, hq⟩ := numerator_denominator_pos_of_height hv
  by_cases hp : 0 < v.1.1
  · exact positive_no_same_height hp hq hv he
  · intro hAdj
    apply positive_no_same_height (v := mirror v) (w := mirror w)
      (by simp [mirror, ne_of_gt hq]; omega) (by simpa [mirror, ne_of_gt hq] using hq)
      (by simpa using hv) (by simpa using he)
    exact (adjacent_mirror_iff v w).mpr hAdj

end Topo.Farey
