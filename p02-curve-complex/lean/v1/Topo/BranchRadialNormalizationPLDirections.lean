import Topo.BranchRadialNormalizationConeChart

/-! Actual local finiteness of directions of an OctahedralPL presentation in
the explicit +e₀ chart. Subdivision endpoints and degenerate pieces are handled. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalizationPLRoute
open MarkedSphere ClassicalInputs

def transverseVector (v : Three) : ℂ := ⟨v 1, v 2⟩

theorem direction_pos_smul {a : ℝ} (ha : 0 < a) (z : ℂ) :
    direction (a • z) = direction z := by
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul]
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem direction_pos_real_mul {a : ℝ} (ha : 0 < a) (z : ℂ) :
    direction ((a : ℂ) * z) = direction z := by
  rw [direction, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  change (((a * ‖z‖)⁻¹ : ℝ) : ℂ) * ((a : ℂ) * z) = ((‖z‖⁻¹ : ℝ) : ℂ) * z
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 1
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

theorem facePair_reverse {p q : Three} (h : OctahedralFacePair p q) :
    OctahedralFacePair q p := by
  obtain ⟨hp, hq, sign, hs, hsp, hsq⟩ := h
  exact ⟨hq, hp, sign, hs, hsq, hsp⟩

theorem faceParam_reverse {p q : Three} (h : OctahedralFacePair p q) (t : unitInterval) :
    faceParam (facePair_reverse h) (unitInterval.symm t) = faceParam h t := by
  have he : mix q p (unitInterval.symm t) = mix p q t := by
    simp only [mix, unitInterval.coe_symm_eq]
    module
  apply Subtype.ext
  change ‖mix q p (unitInterval.symm t)‖⁻¹ • mix q p (unitInterval.symm t) = _
  rw [he]
  rfl

theorem left_incident_direction {q : Three} (h : OctahedralFacePair vertex0 q)
    (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    direction (coneCoord (faceParam h t)) = direction (transverseVector q) := by
  have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (by
    intro he; exact ht0 (Subtype.ext he.symm))
  have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (by
    intro he; exact ht1 (Subtype.ext he))
  have hq0 : 0 ≤ q 0 := by
    obtain ⟨_, _, sign, hs, hp, hq⟩ := h
    have hv : vertex0 0 = 1 := by simp [vertex0, markVector]
    rcases hs 0 with he | he
    · have hh := hq 0; simpa only [he, one_mul] using hh
    · have hh := hp 0; rw [he, hv] at hh; norm_num at hh
  have ha : 0 < (t : ℝ) / (1 - (t : ℝ) + (t : ℝ) * q 0) :=
    div_pos ht0' (add_pos_of_pos_of_nonneg (sub_pos.mpr ht1') (mul_nonneg t.2.1 hq0))
  let a : ℝ := (t : ℝ) / (1 - (t : ℝ) + (t : ℝ) * q 0)
  have he : coneCoord (faceParam h t) = (a : ℂ) * transverseVector q := by
    rw [incident_coordinates h t ht1]
    change (⟨a * q 1, a * q 2⟩ : ℂ) = (a : ℂ) * transverseVector q
    apply Complex.ext <;> simp [transverseVector]
  rw [he]
  exact direction_pos_real_mul ha _

theorem incident_direction {p q : Three} (h : OctahedralFacePair p q)
    (hinc : p = vertex0 ∨ q = vertex0) (t : unitInterval) (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    direction (coneCoord (faceParam h t)) = direction (transverseVector q) ∨
      direction (coneCoord (faceParam h t)) = direction (transverseVector p) := by
  rcases hinc with hp | hq
  · subst p; exact Or.inl (left_incident_direction h t ht0 ht1)
  · subst q
    have hs0 : unitInterval.symm t ≠ 0 := by
      intro he
      have ht := congrArg unitInterval.symm he
      exact ht1 (by simpa using ht)
    have hs1 : unitInterval.symm t ≠ 1 := by
      intro he
      have ht := congrArg unitInterval.symm he
      exact ht0 (by simpa using ht)
    rw [← faceParam_reverse h t]
    exact Or.inr (left_incident_direction (facePair_reverse h) _ hs0 hs1)

theorem pl_directions_near_vertex0 (n : ℕ) (p q : Fin n → Three)
    (hpq : ∀ i, OctahedralFacePair (p i) (q i)) :
    ∃ U : Set Space, IsOpen U ∧ mark 0 ∈ U ∧ ∃ F : Set ℂ, F.Finite ∧
      ∀ z, z ≠ 0 → conePoint z ∈ (⋃ i, radialSegment (p i) (q i)) ∩ U →
        direction z ∈ F := by
  obtain ⟨V, hV, hv0, hinc⟩ := incident_neighborhood n p q hpq
  let E := Set.range (fun i : Fin n × Bool ↦ faceParam (hpq i.1) (if i.2 then 1 else 0))
  have hE : E.Finite := Set.finite_range _
  let U := V ∩ (E \ {mark 0})ᶜ
  let F := Set.range (fun i : Fin n × Bool ↦
    direction (transverseVector (if i.2 then q i.1 else p i.1)))
  refine ⟨U, hV.inter (hE.sdiff.isClosed.isOpen_compl), ?_, F, Set.finite_range _, ?_⟩
  · exact ⟨hv0, fun he ↦ he.2 rfl⟩
  · intro z hz hx
    have hxv : conePoint z ∈ (⋃ i, radialSegment (p i) (q i)) ∩ V := ⟨hx.1, hx.2.1⟩
    rw [hinc] at hxv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxv.1
    rw [radialSegment_eq_range (hpq i.1)] at hi
    obtain ⟨t, ht⟩ := hi
    have hxne : conePoint z ≠ mark 0 := by
      intro he
      exact hz (conePoint_openEmbedding.injective (he.trans conePoint_center.symm))
    have ht0 : t ≠ 0 := by
      intro he
      subst t
      exact hx.2.2 ⟨⟨(i.1, false), ht⟩, hxne⟩
    have ht1 : t ≠ 1 := by
      intro he
      subst t
      exact hx.2.2 ⟨⟨(i.1, true), ht⟩, hxne⟩
    have hc : coneCoord (faceParam (hpq i.1) t) = z := by rw [ht, coneCoord_point]
    rcases incident_direction (hpq i.1) i.2 t ht0 ht1 with hq | hp
    · refine ⟨(i.1, true), ?_⟩
      change direction (transverseVector (q i.1)) = direction z
      rw [← hc]
      exact hq.symm
    · refine ⟨(i.1, false), ?_⟩
      change direction (transverseVector (p i.1)) = direction z
      rw [← hc]
      exact hp.symm

end Topo.BranchRadialNormalizationPLRoute
