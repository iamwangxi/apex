import Topo.BranchRadialNormalizationOctahedralSegments
import Topo.SphereGoodLinkFlag

/-! The twelve normalized straight edges of the actual marked octahedron. -/

noncomputable section
open Set Topology

namespace Topo.OctahedralArcGeometry
open MarkedSphere ClassicalInputs BranchRadialNormalizationPLRoute

def ValidPair (p q : Mark) : Prop := p.val < q.val ∧ p.val % 3 ≠ q.val % 3
instance validPairDec (p q : Mark) : Decidable (ValidPair p q) :=
  inferInstanceAs (Decidable (p.val < q.val ∧ p.val % 3 ≠ q.val % 3))
abbrev Edge := {pq : Mark × Mark // ValidPair pq.1 pq.2}

theorem edge_card : Fintype.card Edge = 12 := by decide

theorem mark_octNorm (p : Mark) : octNorm (markVector p) = 1 := by
  fin_cases p <;> norm_num [octNorm, markVector, Fin.sum_univ_succ, PiLp.single_apply]

-- Finite verification of the signed coordinate faces for all endpoint pairs.
set_option maxHeartbeats 2000000 in
theorem pair_face (p q : Mark) (h : ValidPair p q) :
    OctahedralFacePair (markVector p) (markVector q) := by
  refine ⟨mark_octNorm p, mark_octNorm q,
    (fun i ↦ if markVector p i + markVector q i < 0 then (-1 : ℝ) else 1), ?_, ?_, ?_⟩
  · intro i
    dsimp
    split <;> simp
  · intro i
    fin_cases p <;> fin_cases q <;> simp [ValidPair] at h <;> fin_cases i <;>
      norm_num [markVector, PiLp.single_apply]
  · intro i
    fin_cases p <;> fin_cases q <;> simp [ValidPair] at h <;> fin_cases i <;>
      norm_num [markVector, PiLp.single_apply]

def param (e : Edge) : unitInterval → Space := faceParam (pair_face e.1.1 e.1.2 e.2)

theorem param_continuous (e : Edge) : Continuous (param e) :=
  continuous_faceParam _

theorem normalized_mix_injective {p q : Three} (h : OctahedralFacePair p q)
    (hne : p ≠ q) : Function.Injective (faceParam h) := by
  intro t s hts
  have hv := congrArg Subtype.val hts
  have hn := congrArg octNorm hv
  change octNorm (‖mix p q t‖⁻¹ • mix p q t) =
    octNorm (‖mix p q s‖⁻¹ • mix p q s) at hn
  rw [octNorm_smul _ _ (inv_nonneg.mpr (norm_nonneg _)),
    octNorm_smul _ _ (inv_nonneg.mpr (norm_nonneg _)),
    face_mix_octNorm h, face_mix_octNorm h, mul_one, mul_one] at hn
  change ‖mix p q t‖⁻¹ • mix p q t = ‖mix p q s‖⁻¹ • mix p q s at hv
  rw [← hn] at hv
  have hm : mix p q t = mix p q s := by
    have hh := congrArg (fun v : Three ↦ ‖mix p q t‖ • v) hv
    simpa only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (face_mix_nonzero h t)),
      one_smul] using hh
  apply Subtype.ext
  apply AffineMap.lineMap_injective ℝ hne
  simpa only [mix, AffineMap.lineMap_apply_module] using hm

theorem param_injective (e : Edge) : Function.Injective (param e) := by
  apply normalized_mix_injective
  intro h
  have he : mark e.1.1 = mark e.1.2 := Subtype.ext h
  have hp := congrArg Fin.val (mark_injective he)
  have hlt := e.2.1
  omega

@[simp] theorem param_start (e : Edge) : param e 0 = mark e.1.1 := by
  apply Subtype.ext
  change ‖mix (markVector e.1.1) (markVector e.1.2) 0‖⁻¹ •
    mix (markVector e.1.1) (markVector e.1.2) 0 = markVector e.1.1
  have hn : ‖markVector e.1.1‖ = 1 := by
    generalize e.1.1 = p
    fin_cases p <;> simp [markVector]
  simp [mix, hn]

@[simp] theorem param_finish (e : Edge) : param e 1 = mark e.1.2 := by
  apply Subtype.ext
  change ‖mix (markVector e.1.1) (markVector e.1.2) 1‖⁻¹ •
    mix (markVector e.1.1) (markVector e.1.2) 1 = markVector e.1.2
  have hn : ‖markVector e.1.2‖ = 1 := by
    generalize e.1.2 = p
    fin_cases p <;> simp [markVector]
  simp [mix, hn]

/-- Positive signed coordinates identify the two endpoint labels of an
interior octahedral edge point, including their signs. -/
def positiveLabels (v : Three) : Finset Mark :=
  Finset.univ.filter (fun i ↦ 0 < ∑ k : Fin 3, markVector i k * v k)

-- Enumerate the six labels and all valid pairs, then prove real inequalities.
set_option maxHeartbeats 4000000 in
theorem positiveLabels_mix (p q : Mark) (hpq : ValidPair p q) (t a : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (ha : 0 < a) :
    positiveLabels (a • ((1 - t) • markVector p + t • markVector q)) = {p, q} := by
  ext i
  simp only [positiveLabels, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  fin_cases p <;> fin_cases q <;> simp [ValidPair] at hpq <;> fin_cases i <;>
    norm_num [markVector, Fin.sum_univ_succ, PiLp.single_apply,
      PiLp.smul_apply, smul_eq_mul] <;>
    nlinarith [mul_pos ha ht0, mul_pos ha (sub_pos.mpr ht1)]

theorem positiveLabels_param (e : Edge) (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    positiveLabels (param e t).1 = {e.1.1, e.1.2} := by
  apply positiveLabels_mix _ _ e.2
  · exact lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
  · exact lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
  · exact inv_pos.mpr (norm_pos_iff.mpr (face_mix_nonzero (pair_face _ _ e.2) t))

theorem positiveLabels_mark (p : Mark) : positiveLabels (markVector p) = {p} := by
  ext i
  fin_cases p <;> fin_cases i <;>
    norm_num [positiveLabels, markVector, Fin.sum_univ_succ, PiLp.single_apply]

theorem param_avoids (e : Edge) (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    param e t ∉ marks := by
  rintro ⟨i, hi⟩
  have h := congrArg (fun x : Space ↦ positiveLabels x.1) hi
  change positiveLabels (markVector i) = positiveLabels (param e t).1 at h
  rw [positiveLabels_mark, positiveLabels_param e t ht0 ht1] at h
  have hc := congrArg Finset.card h
  have hne : e.1.1 ≠ e.1.2 := fun h ↦ (Nat.ne_of_lt e.2.1) (congrArg Fin.val h)
  simp [Finset.card_pair hne] at hc

def witness (e : Edge) : SegmentWitness (Set.range (param e)) where
  first := e.1.1
  last := e.1.2
  distinct := fun h ↦ (Nat.ne_of_lt e.2.1) (congrArg Fin.val h)
  param := param e
  continuous := param_continuous e
  injective := param_injective e
  image := rfl
  start := param_start e
  finish := param_finish e
  avoids := param_avoids e

def arc (e : Edge) : Arc := ⟨Set.range (param e), Or.inl ⟨witness e⟩⟩

theorem arc_ends (e : Edge) : (arc e).ends = {e.1.1, e.1.2} := (witness e).endpoints

theorem pair_injective : Function.Injective (fun e : Edge ↦ ({e.1.1, e.1.2} : Finset Mark)) := by
  intro e f h
  change ({e.1.1, e.1.2} : Finset Mark) = {f.1.1, f.1.2} at h
  have hp : e.1.1 ∈ ({f.1.1, f.1.2} : Finset Mark) := by rw [← h]; simp
  have hq : e.1.2 ∈ ({f.1.1, f.1.2} : Finset Mark) := by rw [← h]; simp
  have hp' : f.1.1 ∈ ({e.1.1, e.1.2} : Finset Mark) := by rw [h]; simp
  have hq' : f.1.2 ∈ ({e.1.1, e.1.2} : Finset Mark) := by rw [h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hp' hq'
  have he := e.2.1
  have hf := f.2.1
  apply Subtype.ext
  apply Prod.ext
  · rcases hp with hp | hp
    · exact hp
    · rcases hp' with hp' | hp'
      · exact hp'.symm
      · have h1 := congrArg Fin.val hp
        have h2 := congrArg Fin.val hp'
        omega
  · rcases hq with hq | hq
    · rcases hq' with hq' | hq'
      · have h1 := congrArg Fin.val hq
        have h2 := congrArg Fin.val hq'
        omega
      · exact hq'.symm
    · exact hq

theorem interiors_disjoint (e f : Edge) (hne : e ≠ f) :
    Disjoint (arc e).interior (arc f).interior := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨t, rfl⟩, hm⟩ ⟨⟨s, hs⟩, _⟩
  have ht0 : t ≠ 0 := fun h ↦ hm (by rw [h, param_start]; exact Set.mem_range_self _)
  have ht1 : t ≠ 1 := fun h ↦ hm (by rw [h, param_finish]; exact Set.mem_range_self _)
  have hs0 : s ≠ 0 := fun h ↦ hm (by rw [← hs, h, param_start]; exact Set.mem_range_self _)
  have hs1 : s ≠ 1 := fun h ↦ hm (by rw [← hs, h, param_finish]; exact Set.mem_range_self _)
  have h := congrArg (fun x : Space ↦ positiveLabels x.1) hs
  rw [positiveLabels_param f s hs0 hs1, positiveLabels_param e t ht0 ht1] at h
  exact hne (pair_injective h.symm)

end Topo.OctahedralArcGeometry
