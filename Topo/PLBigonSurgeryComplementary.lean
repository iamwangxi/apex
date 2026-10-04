import Topo.PLBigonSurgeryCornerNormal

/-!
# The complementary arc of a boundary arc

If `ℓ` is an embedded interval inside the boundary circle of a closed disk patch `D`, the rest of
the boundary circle is again an embedded interval `μ` with the same endpoints; the two meet only in
the endpoints and cover the whole frontier.  This is the tool for the boundary bookkeeping of the
gluing steps.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem complementary_arc_core {X : Type*} [TopologicalSpace X] (c : Circle → X)
    (hc : Function.Injective c) (hcc : Continuous c) (η : C(unitInterval, Circle))
    (ψ : C(unitInterval, ℝ)) (hmono : StrictMono ψ) (hexp : ∀ t, η t = Circle.exp (ψ t))
    (hlt : ψ 1 - ψ 0 < 2 * π) :
    ∃ μ : C(unitInterval, X), Function.Injective μ ∧ μ 0 = c (η 0) ∧ μ 1 = c (η 1) ∧
      Set.range (fun t ↦ c (η t)) ∩ Set.range μ = {c (η 0), c (η 1)} ∧
      Set.range c = Set.range (fun t ↦ c (η t)) ∪ Set.range μ := by
  have hπ := Real.pi_pos
  have h01 : ψ 0 < ψ 1 := hmono (by
    change (0 : ℝ) < 1
    norm_num)
  set δ : ℝ := 2 * π - (ψ 1 - ψ 0) with hδ
  have hδpos : 0 < δ := by linarith
  have hδlt : δ < 2 * π := by linarith
  let μ : C(unitInterval, X) :=
    ⟨fun τ ↦ c (Circle.exp (ψ 0 - δ * (τ : ℝ))),
      hcc.comp (Circle.exp.continuous.comp (by fun_prop))⟩
  have hμ_apply : ∀ τ : unitInterval, μ τ = c (Circle.exp (ψ 0 - δ * (τ : ℝ))) := fun _ ↦ rfl
  have hψmono : ∀ s : unitInterval, ψ 0 ≤ ψ s ∧ ψ s ≤ ψ 1 := fun s ↦
    ⟨hmono.monotone (by
      change (0 : ℝ) ≤ s
      exact s.2.1), hmono.monotone (by
      change (s : ℝ) ≤ 1
      exact s.2.2)⟩
  have hexp_eq : ∀ x y : ℝ, Circle.exp x = Circle.exp y → ∃ m : ℤ, x = y + m * (2 * π) :=
    fun x y h ↦ Circle.exp_eq_exp.mp h
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · -- injective
    intro τ σ h
    rw [hμ_apply, hμ_apply] at h
    obtain ⟨m, hm⟩ := hexp_eq _ _ (hc h)
    have hτ0 := τ.2.1
    have hτ1 := τ.2.2
    have hσ0 := σ.2.1
    have hσ1 := σ.2.2
    have hlt1 : (m : ℝ) < 1 := by nlinarith
    have hgt1 : (-1 : ℝ) < m := by nlinarith
    have hm0 : m = 0 := by
      have h1 : m < 1 := by exact_mod_cast hlt1
      have h2 : -1 < m := by exact_mod_cast hgt1
      omega
    rw [hm0] at hm
    apply Subtype.ext
    change (τ : ℝ) = σ
    push_cast at hm
    have : δ * ((σ : ℝ) - τ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hδpos.ne'
    · linarith
  · rw [hμ_apply]
    change c (Circle.exp (ψ 0 - δ * 0)) = c (η 0)
    rw [hexp 0]
    simp
  · rw [hμ_apply]
    change c (Circle.exp (ψ 0 - δ * 1)) = c (η 1)
    rw [hexp 1]
    congr 1
    exact Circle.exp_eq_exp.mpr ⟨-1, by rw [hδ]; push_cast; ring⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨⟨s, rfl⟩, ⟨τ, hτ⟩⟩
      rw [hμ_apply] at hτ
      have hη := hc hτ.symm
      rw [hexp s] at hη
      obtain ⟨m, hm⟩ := hexp_eq _ _ hη
      have hτ0 := τ.2.1
      have hτ1 := τ.2.2
      obtain ⟨hs0, hs1⟩ := hψmono s
      have hm1 : (0 : ℝ) ≤ m := by nlinarith
      have hm2 : (m : ℝ) ≤ 1 := by nlinarith
      have hm01 : m = 0 ∨ m = 1 := by
        have h1 : 0 ≤ m := by exact_mod_cast hm1
        have h2 : m ≤ 1 := by exact_mod_cast hm2
        omega
      rcases hm01 with rfl | rfl
      · left
        have hψs : ψ s = ψ 0 := by push_cast at hm; nlinarith
        have : s = 0 := hmono.injective hψs
        rw [this]
      · right
        have hψs : ψ s = ψ 1 := by
          push_cast at hm
          rw [hδ] at hm
          nlinarith
        have : s = 1 := hmono.injective hψs
        rw [this]
        exact Set.mem_singleton_iff.mpr rfl
    · rintro x (rfl | rfl)
      · refine ⟨⟨0, rfl⟩, ⟨0, ?_⟩⟩
        rw [hμ_apply]
        change c (Circle.exp (ψ 0 - δ * 0)) = c (η 0)
        rw [hexp 0]
        try simp
      · refine ⟨⟨1, rfl⟩, ⟨1, ?_⟩⟩
        rw [hμ_apply]
        change c (Circle.exp (ψ 0 - δ * 1)) = c (η 1)
        rw [hexp 1]
        congr 1
        exact Circle.exp_eq_exp.mpr ⟨-1, by rw [hδ]; push_cast; ring⟩
  · apply Set.Subset.antisymm
    · rintro x ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      have hp2 : 0 < 2 * π := by positivity
      set θ' := toIcoMod hp2 (ψ 0) θ with hθ'
      have hθmem := toIcoMod_mem_Ico hp2 (ψ 0) θ
      have hθeq : Circle.exp θ = Circle.exp θ' := by
        have h := toIcoMod_add_toIcoDiv_zsmul hp2 (ψ 0) θ
        rw [← h, Circle.exp_add]
        simp [← hθ']
      rw [hθeq]
      by_cases hle : θ' ≤ ψ 1
      · left
        obtain ⟨s, hs⟩ := intermediate_value_univ (0 : unitInterval) 1 ψ.continuous
          (show θ' ∈ Set.Icc (ψ 0) (ψ 1) from ⟨hθmem.1, hle⟩)
        exact ⟨s, by show c (η s) = _; rw [hexp s, hs]⟩
      · right
        have hgt : ψ 1 < θ' := not_le.mp hle
        have hτ : 0 ≤ (ψ 0 - (θ' - 2 * π)) / δ ∧ (ψ 0 - (θ' - 2 * π)) / δ ≤ 1 := by
          constructor
          · apply div_nonneg _ hδpos.le
            linarith [hθmem.2]
          · rw [div_le_one hδpos]
            rw [hδ]
            linarith
        refine ⟨⟨(ψ 0 - (θ' - 2 * π)) / δ, hτ⟩, ?_⟩
        rw [hμ_apply]
        change c (Circle.exp (ψ 0 - δ * ((ψ 0 - (θ' - 2 * π)) / δ))) = _
        congr 1
        have : ψ 0 - δ * ((ψ 0 - (θ' - 2 * π)) / δ) = θ' - 2 * π := by
          field_simp
          ring
        rw [this]
        exact Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
    · rintro x (⟨t, rfl⟩ | ⟨τ, rfl⟩)
      · exact ⟨η t, rfl⟩
      · exact ⟨_, (hμ_apply τ).symm⟩

/-- The boundary circle of a disk patch. -/
def bdryCircle {D : Set Space} (P : DiskPatch D) : C(Circle, Space) :=
  ⟨(DiskArc.Patch.patchCoordinates P).map ∘ GenusTwo.boundaryPoint,
    (DiskArc.Patch.patchCoordinates P).map.continuous.comp
      GenusTwoPreimages.disk_boundaryPoint_continuous⟩

theorem bdryCircle_injective {D : Set Space} (P : DiskPatch D) :
    Function.Injective (bdryCircle P) :=
  (DiskArc.Patch.patchCoordinates P).injective.comp
    GenusTwoPreimages.disk_boundaryPoint_injective

theorem bdryCircle_range {D : Set Space} (P : DiskPatch D) :
    Set.range (bdryCircle P) = frontier D := by
  have h := diskPatch_frontier_eq P
  rw [← h]
  change Set.range ((DiskArc.Patch.patchCoordinates P).map ∘ GenusTwo.boundaryPoint) = _
  rw [Set.range_comp, GenusTwoPreimages.disk_boundaryPoint_range]

/-- The boundary circle of a disk patch is homeomorphic to its frontier. -/
def bdryHomeo {D : Set Space} (P : DiskPatch D) : Circle ≃ₜ frontier D :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun z : Circle ↦ (⟨bdryCircle P z, by
        rw [← bdryCircle_range P]
        exact Set.mem_range_self z⟩ : frontier D))
      ⟨fun z w h ↦ by
        have h' : bdryCircle P z = bdryCircle P w := Subtype.mk.inj h
        exact bdryCircle_injective P h', fun x ↦ by
        have hx : x.1 ∈ Set.range (bdryCircle P) := by
          rw [bdryCircle_range P]
          exact x.2
        obtain ⟨z, hz⟩ := hx
        exact ⟨z, Subtype.ext hz⟩⟩)
    ((bdryCircle P).continuous.subtype_mk _)

theorem bdryHomeo_val {D : Set Space} (P : DiskPatch D) (z : Circle) :
    ((bdryHomeo P z : frontier D) : Space) = bdryCircle P z := rfl

/-- The complementary arc of a boundary arc of a disk patch. -/
theorem exists_complementary_arc {D : Set Space} (P : DiskPatch D) {ℓ : C(unitInterval, Space)}
    (hℓ : Function.Injective ℓ) (hsub : Set.range ℓ ⊆ frontier D) :
    ∃ μ : C(unitInterval, Space), Function.Injective μ ∧ μ 0 = ℓ 0 ∧ μ 1 = ℓ 1 ∧
      Set.range ℓ ∩ Set.range μ = {ℓ 0, ℓ 1} ∧ frontier D = Set.range ℓ ∪ Set.range μ := by
  let H := bdryHomeo P
  let η : C(unitInterval, Circle) :=
    ⟨fun τ ↦ H.symm ⟨ℓ τ, hsub (Set.mem_range_self τ)⟩,
      H.symm.continuous.comp (ℓ.continuous.subtype_mk _)⟩
  have hcη : ∀ τ, bdryCircle P (η τ) = ℓ τ := by
    intro τ
    have h := H.apply_symm_apply ⟨ℓ τ, hsub (Set.mem_range_self τ)⟩
    exact congrArg Subtype.val h
  have hη : Function.Injective η := by
    intro s t h
    apply hℓ
    rw [← hcη s, ← hcη t, h]
  have hfun : (fun t ↦ bdryCircle P (η t)) = ℓ := funext hcη
  obtain ⟨ψ, hmono | hanti, hexp, hlt⟩ := arc_in_circle η hη
  · have hlt' : ψ 1 - ψ 0 < 2 * π := lt_of_le_of_lt (le_abs_self _) hlt
    obtain ⟨μ, hinj, h0, h1, hint, hunion⟩ :=
      complementary_arc_core (bdryCircle P) (bdryCircle_injective P) (bdryCircle P).continuous
        η ψ hmono hexp hlt'
    rw [hfun] at hint hunion
    rw [hcη 0] at h0
    rw [hcη 1] at h1
    refine ⟨μ, hinj, h0, h1, ?_, ?_⟩
    · rw [hint, hcη 0, hcη 1]
    · rw [← bdryCircle_range P, hunion]
  · -- reverse the arc
    let σ : C(unitInterval, unitInterval) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    have hσinj : Function.Injective σ := unitInterval.symm_involutive.injective
    have hσsurj : Function.Surjective σ := unitInterval.symm_involutive.surjective
    let η' : C(unitInterval, Circle) := η.comp σ
    let ψ' : C(unitInterval, ℝ) := ψ.comp σ
    have hmono' : StrictMono ψ' := by
      intro s t hst
      have : σ t < σ s := by
        change unitInterval.symm t < unitInterval.symm s
        rw [Subtype.mk_lt_mk]
        change 1 - (t : ℝ) < 1 - (s : ℝ)
        have : (s : ℝ) < t := hst
        linarith
      exact hanti this
    have hexp' : ∀ t, η' t = Circle.exp (ψ' t) := fun t ↦ hexp (σ t)
    have hlt' : ψ' 1 - ψ' 0 < 2 * π := by
      change ψ (unitInterval.symm 1) - ψ (unitInterval.symm 0) < 2 * π
      rw [unitInterval.symm_one, unitInterval.symm_zero]
      have := neg_abs_le (ψ 1 - ψ 0)
      linarith [abs_sub_comm (ψ 1) (ψ 0), le_abs_self (ψ 0 - ψ 1), abs_sub_comm (ψ 0) (ψ 1)]
    obtain ⟨μ', hinj, h0, h1, hint, hunion⟩ :=
      complementary_arc_core (bdryCircle P) (bdryCircle_injective P) (bdryCircle P).continuous
        η' ψ' hmono' hexp' hlt'
    have hrange_ℓ : Set.range (fun t ↦ bdryCircle P (η' t)) = Set.range ℓ := by
      rw [show (fun t ↦ bdryCircle P (η' t)) = fun t ↦ ℓ (σ t) from funext fun t ↦ hcη (σ t)]
      exact hσsurj.range_comp ℓ
    rw [hrange_ℓ] at hint hunion
    let μ : C(unitInterval, Space) := μ'.comp σ
    have hμrange : Set.range μ = Set.range μ' := hσsurj.range_comp μ'
    have hη'0 : bdryCircle P (η' 0) = ℓ 1 := by
      change bdryCircle P (η (unitInterval.symm 0)) = _
      rw [unitInterval.symm_zero, hcη]
    have hη'1 : bdryCircle P (η' 1) = ℓ 0 := by
      change bdryCircle P (η (unitInterval.symm 1)) = _
      rw [unitInterval.symm_one, hcη]
    refine ⟨μ, hinj.comp hσinj, ?_, ?_, ?_, ?_⟩
    · change μ' (unitInterval.symm 0) = _
      rw [unitInterval.symm_zero, h1, hη'1]
    · change μ' (unitInterval.symm 1) = _
      rw [unitInterval.symm_one, h0, hη'0]
    · rw [hμrange, hint, hη'0, hη'1, Set.pair_comm]
    · rw [hμrange, ← bdryCircle_range P, hunion]

end Topo.PLBigonSurgery
