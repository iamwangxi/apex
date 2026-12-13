import Topo.FareyArithmetic
import Mathlib.Data.Rat.Lemmas

/-! Canonical representatives and the identification with `ℚ ∪ {∞}`. -/
noncomputable section
namespace Topo.Farey

def ofRat (r : ℚ) : Vertex :=
  ⟨(r.num, r.den), ⟨(primitive_iff_gcd _).mpr (by
    simpa [Int.gcd_def] using r.reduced),
    by positivity, fun hz ↦ by
      have hd : r.den = 0 := by dsimp at hz; exact_mod_cast hz
      exact (r.den_nz hd).elim⟩⟩

def fromSlope : Option ℚ → Vertex
  | none => infinity
  | some r => ofRat r

def slope (v : Vertex) : Option ℚ :=
  if v.1.2 = 0 then none else some ((v.1.1 : ℚ) / (v.1.2 : ℚ))

@[simp] theorem slope_fromSlope (r : Option ℚ) : slope (fromSlope r) = r := by
  cases r with
  | none => simp [fromSlope, slope, infinity]
  | some r =>
    simp [fromSlope, slope, ofRat, Rat.num_div_den]

@[simp] theorem fromSlope_slope (v : Vertex) : fromSlope (slope v) = v := by
  by_cases hq : v.1.2 = 0
  · apply Subtype.ext
    simp [slope, hq, fromSlope, infinity]
    exact Prod.ext (v.2.2.2 hq).symm hq.symm
  · have hqpos : 0 < v.1.2 := lt_of_le_of_ne v.2.2.1 (Ne.symm hq)
    have hcop : Nat.Coprime v.1.1.natAbs v.1.2.natAbs :=
      (primitive_iff_gcd v.1).mp v.2.1
    apply Subtype.ext
    simp only [slope, ite_eq_right hq, fromSlope, ofRat]
    exact Prod.ext (Rat.num_div_eq_of_coprime hqpos hcop)
      (Rat.den_div_eq_of_coprime hqpos hcop)

def slopeEquiv : Vertex ≃ Option ℚ where
  toFun := slope
  invFun := fromSlope
  left_inv := fromSlope_slope
  right_inv := slope_fromSlope

def signEquivalent (v w : Vec) : Prop := v = w ∨ v = (-w.1, -w.2)

theorem normalized_unique {v w : Vec} (hv : Normalized v) (hw : Normalized w)
    (he : signEquivalent v w) : v = w := by
  rcases he with he | he
  · exact he
  · have hp := congrArg Prod.fst he
    have hq := congrArg Prod.snd he
    have hv0 : v.2 = 0 := by dsimp at hq; have := hv.1; have := hw.1; omega
    have hw0 : w.2 = 0 := by dsimp at hq; omega
    have := hv.2 hv0
    have := hw.2 hw0
    dsimp at hp
    omega

/-- Every primitive vector has exactly one normalized representative modulo sign. -/
theorem normalized_exists_unique (v : Vec) (hv : Primitive v) :
    ∃! w : Vec, Primitive w ∧ Normalized w ∧ signEquivalent w v := by
  have hneg : Primitive (-v.1, -v.2) := by
    obtain ⟨⟨r, s⟩, hs⟩ := hv
    exact ⟨(-r, -s), by simpa [det] using hs⟩
  have hzero : v.2 = 0 → v.1 = 1 ∨ v.1 = -1 := by
    intro hz
    have hg := (primitive_iff_gcd v).mp hv
    have ha : v.1.natAbs = 1 := by simpa [hz] using hg
    exact Int.natAbs_eq_iff.mp ha
  have hex : ∃ w : Vec, Primitive w ∧ Normalized w ∧ signEquivalent w v := by
    by_cases hq : 0 < v.2
    · exact ⟨v, hv, ⟨le_of_lt hq, fun hz ↦ by omega⟩, Or.inl rfl⟩
    · by_cases hq0 : v.2 = 0
      · rcases hzero hq0 with hp | hp
        · exact ⟨v, hv, ⟨by omega, fun _ ↦ hp⟩, Or.inl rfl⟩
        · exact ⟨(-v.1, -v.2), hneg, ⟨by dsimp; omega, fun _ ↦ by dsimp; omega⟩,
            Or.inr rfl⟩
      · exact ⟨(-v.1, -v.2), hneg, ⟨by dsimp; omega, fun hz ↦ by dsimp at hz; omega⟩,
          Or.inr rfl⟩
  obtain ⟨w, hwP, hwN, hwE⟩ := hex
  refine ⟨w, ⟨hwP, hwN, hwE⟩, ?_⟩
  rintro z ⟨_, hzN, hzE⟩
  apply normalized_unique hzN hwN
  rcases hzE with hz | hz <;> rcases hwE with hw | hw
  · exact Or.inl (hz.trans hw.symm)
  · right
    rw [hz, hw]
    simp
  · right
    rw [hz, hw]
  · exact Or.inl (hz.trans hw.symm)

end Topo.Farey
