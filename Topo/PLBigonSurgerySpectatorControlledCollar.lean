import Topo.PLBigonSurgerySpectatorObstacleProfile
import Topo.PLBigonSurgerySpectatorHalfRSide

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem controlled_profile_disk (hJ : JordanSchoenflies) {a b : Arc} {E C U T : Set Space}
    (P : DiskPatch E) (hC : IsClosed C) (hU : IsOpen U) (hEU : E ⊆ U) (hT : IsOpen T)
    {src θ : C(unitInterval, Space)} (hsrc : Function.Injective src)
    (hsrcE : Set.range src = a.1 ∩ E)
    (hs0 : src 0 ∈ frontier E) (hs1 : src 1 ∈ frontier E)
    (hθ : Function.Injective θ) (hθE : Set.range θ ⊆ frontier E)
    (hθ0 : θ 0 = src 0) (hθ1 : θ 1 = src 1) (hθT : Set.range θ ⊆ T)
    (hθa : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ a.1)
    (hθb : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ closure (b.1 \ E))
    (hθC : ∀ t, t ≠ 0 → t ≠ 1 → θ t ∉ C)
    (hsrcb : ∀ t, t ≠ 0 → t ≠ 1 → src t ∈ frontier E →
      src t ∉ closure (b.1 \ E)) :
    ∃ (D : Set Space) (PD : DiskPatch D), E ⊆ D ∧ D ⊆ U ∧ a.1 ∩ D = a.1 ∩ E ∧
      src 0 ∈ frontier D ∧ src 1 ∈ frontier D ∧
      (∀ t, t ≠ 0 → t ≠ 1 → src t ∈ interior D) ∧
      ∃ β : C(unitInterval, Space), Function.Injective β ∧ Set.range β ⊆ frontier D ∧
        β 0 = src 0 ∧ β 1 = src 1 ∧ Set.range β ⊆ T ∧
        ∀ t, t ≠ 0 → t ≠ 1 → β t ∉ b.1 ∪ C := by
  obtain ⟨E', ⟨P'⟩, -, hEint', hEfr'⟩ := exists_complement_patch hJ P
  let q := DiskArc.Patch.patchCoordinates P'
  let η : C(unitInterval, GenusTwo.Disk) :=
    ⟨fun t ↦ q.equiv.symm ⟨θ t, P'.closed.frontier_subset (hEfr' ▸ hθE ⟨t, rfl⟩)⟩,
      q.equiv.symm.continuous.comp (θ.continuous.subtype_mk _)⟩
  have hηmap : ∀ t, q.map (η t) = θ t := by
    intro t
    exact congrArg Subtype.val (q.equiv.apply_symm_apply _)
  have hηnorm : ∀ t, ‖(η t).1‖ = 1 := by
    intro t
    apply (q.boundary _).mp
    change q.map (η t) ∈ frontier E'
    rw [hηmap, hEfr']
    exact hθE ⟨t, rfl⟩
  have hηinj : Function.Injective η := fun s t he ↦ hθ (by rw [← hηmap s, ← hηmap t, he])
  let Θ : Set ℂ := Set.range fun t : unitInterval ↦ (η t).1
  have hΘc : IsClosed Θ := (isCompact_range (continuous_subtype_val.comp η.continuous)).isClosed
  have hΘne : Θ.Nonempty := ⟨(η 0).1, ⟨0, rfl⟩⟩
  let A := coordinateObstacle q (closure (a.1 \ E))
  let B := coordinateObstacle q (closure (b.1 \ E))
  let K := coordinateObstacle q C
  let N := coordinateObstacle q Uᶜ
  let M := coordinateObstacle q Tᶜ
  let u0 := (η 0).1
  let u1 := (η 1).1
  let ρ := shrinkBudget A B K N M Θ u0 u1
  let l : ℂ → ℝ := fun u ↦ 1 - ρ u
  have hlc : Continuous l := continuous_const.sub (shrinkBudget_continuous _ _ _ _ _ _ _ _)
  have hl : ∀ u : ℂ, ‖u‖ = 1 → 1 / 2 ≤ l u := by
    intro u _
    have hcap := (shrinkBudget_bounds A B K N M Θ u0 u1 u).2.1
    change 1 / 2 ≤ 1 - ρ u
    linarith
  have hu : ∀ u : ℂ, ‖u‖ = 1 → l u ≤ 1 := by
    intro u _
    have hnon := (shrinkBudget_bounds A B K N M Θ u0 u1 u).1
    change 1 - ρ u ≤ 1
    linarith
  have hpos : ∀ (Q : Set Space), IsClosed Q → ∀ u : GenusTwo.Disk,
      ‖u.1‖ = 1 → q.map u ∉ Q → 0 < Metric.infDist u.1 (coordinateObstacle q Q) := by
    intro Q hQ u hun hx
    exact ((coordinateObstacle_closed q hQ).notMem_iff_infDist_pos
      (coordinateObstacle_nonempty q)).mp (coordinateObstacle_not_mem q u hun hx)
  have hcl := source_closure_legs hsrc hsrcE
  have hsrcmem : ∀ t, src t ∈ a.1 ∩ E := fun t ↦ hsrcE ▸ Set.mem_range_self t
  have hneq : ∀ t, t ≠ 0 → t ≠ 1 → ∀ u : GenusTwo.Disk, q.map u = src t →
      u.1 ≠ u0 ∧ u.1 ≠ u1 := by
    intro t ht0 ht1 u hx
    constructor
    · intro he
      have heu : u = η 0 := Subtype.ext he
      have hxt : src t = src 0 := by rw [← hx, heu, hηmap, hθ0]
      exact ht0 (hsrc hxt)
    · intro he
      have heu : u = η 1 := Subtype.ext he
      have hxt : src t = src 1 := by rw [← hx, heu, hηmap, hθ1]
      exact ht1 (hsrc hxt)
  have hsrcΘ : ∀ t, t ≠ 0 → t ≠ 1 → ∀ u : GenusTwo.Disk, q.map u = src t → u.1 ∉ Θ := by
    intro t ht0 ht1 u hx
    rintro ⟨v, hv⟩
    have hev : η v = u := Subtype.ext hv
    have hxt : θ v = src t := by rw [← hηmap, hev, hx]
    by_cases hv0 : v = 0
    · rw [hv0, hθ0] at hxt
      exact ht0 (hsrc hxt.symm)
    by_cases hv1 : v = 1
    · rw [hv1, hθ1] at hxt
      exact ht1 (hsrc hxt.symm)
    exact hθa v hv0 hv1 (hxt ▸ (hsrcmem t).1)
  have hsrcpos : ∀ t, t ≠ 0 → t ≠ 1 → ∀ u : GenusTwo.Disk,
      ‖u.1‖ = 1 → q.map u = src t → src t ∈ frontier E → 0 < ρ u.1 := by
    intro t ht0 ht1 u hun hx hxfr
    have hA : 0 < Metric.infDist u.1 A := hpos _ isClosed_closure u hun (by
      rw [hx]
      intro hxcl
      rcases hcl ⟨hxcl, (hsrcmem t).2⟩ with he | he
      · exact ht0 (hsrc he)
      · exact ht1 (hsrc he))
    have hB : 0 < Metric.infDist u.1 B := hpos _ isClosed_closure u hun (by
      rw [hx]; exact hsrcb t ht0 ht1 hxfr)
    have hN : 0 < Metric.infDist u.1 N := hpos _ hU.isClosed_compl u hun (by
      rw [hx]; exact fun hnot ↦ hnot (hEU (hsrcmem t).2))
    have hΘ : 0 < Metric.infDist u.1 Θ :=
      (hΘc.notMem_iff_infDist_pos hΘne).mp (hsrcΘ t ht0 ht1 u hx)
    obtain ⟨hne0, hne1⟩ := hneq t ht0 ht1 u hx
    exact shrinkBudget_pos hA hB hN
      (by linarith [Metric.infDist_nonneg (x := u.1) (s := K)])
      (by linarith [Metric.infDist_nonneg (x := u.1) (s := M)]) hne0 hne1
  have hθpos : ∀ t, t ≠ 0 → t ≠ 1 → 0 < ρ (η t).1 := by
    intro t ht0 ht1
    have hA : 0 < Metric.infDist (η t).1 A := hpos _ isClosed_closure (η t) (hηnorm t) (by
      rw [hηmap]
      intro hxcl
      exact hθa t ht0 ht1 (closure_minimal Set.sdiff_subset (arc_isClosed a) hxcl))
    have hB : 0 < Metric.infDist (η t).1 B := hpos _ isClosed_closure (η t) (hηnorm t) (by
      rw [hηmap]; exact hθb t ht0 ht1)
    have hN : 0 < Metric.infDist (η t).1 N := hpos _ hU.isClosed_compl (η t) (hηnorm t) (by
      rw [hηmap]; exact fun hnot ↦ hnot (hEU (P.closed.frontier_subset (hθE ⟨t, rfl⟩))))
    have hK : 0 < Metric.infDist (η t).1 K := hpos _ hC (η t) (hηnorm t) (by
      rw [hηmap]; exact hθC t ht0 ht1)
    have hM : 0 < Metric.infDist (η t).1 M := hpos _ hT.isClosed_compl (η t) (hηnorm t) (by
      rw [hηmap]; exact fun hnot ↦ hnot (hθT ⟨t, rfl⟩))
    have hn0 : (η t).1 ≠ u0 := fun he ↦ ht0 (hηinj (Subtype.ext he))
    have hn1 : (η t).1 ≠ u1 := fun he ↦ ht1 (hηinj (Subtype.ext he))
    exact shrinkBudget_pos hA hB hN
      (by linarith [Metric.infDist_nonneg (x := (η t).1) (s := Θ)])
      (by linarith [Metric.infDist_nonneg (x := (η t).1) (s := Θ)]) hn0 hn1
  obtain ⟨D, PD, hED, hDout, hfixfr, hinside, hboundary⟩ :=
    profile_collar hJ P P' hEint' hEfr' hlc hl hu
  have hDU : D ⊆ U := by
    intro x hxD
    by_cases hxE : x ∈ E
    · exact hEU hxE
    obtain ⟨w, hwn, hwx, hw0, hwthin⟩ := hDout x hxD hxE
    by_contra hxU
    have hmem : w.1 ∈ N := coordinateObstacle_mem q w (hwx ▸ hxU)
    obtain ⟨-, -, -, -, hρN, -, -, -, -⟩ :=
      shrinkBudget_bounds A B K N M Θ u0 u1 (w.1 / (‖w.1‖ : ℂ))
    exact annulus_avoids hw0 hwn hwthin hρN hmem
  have haD : a.1 ∩ D = a.1 ∩ E := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxa, hxD⟩
      by_cases hxE : x ∈ E
      · exact ⟨hxa, hxE⟩
      obtain ⟨w, hwn, hwx, hw0, hwthin⟩ := hDout x hxD hxE
      have hmem : w.1 ∈ A := coordinateObstacle_mem q w
        (hwx ▸ subset_closure (show x ∈ a.1 \ E from ⟨hxa, hxE⟩))
      obtain ⟨-, -, hρA, -, -, -, -, -, -⟩ :=
        shrinkBudget_bounds A B K N M Θ u0 u1 (w.1 / (‖w.1‖ : ℂ))
      exact False.elim (annulus_avoids hw0 hwn hwthin hρA hmem)
    · exact fun x hx ↦ ⟨hx.1, hED hx.2⟩
  have hρ0 : ρ u0 = 0 := shrinkBudget_zero_left _ _ _ _ _ _ _ _
  have hρ1 : ρ u1 = 0 := shrinkBudget_zero_right _ _ _ _ _ _ _ _
  have hs0D : src 0 ∈ frontier D := by
    rw [← hθ0, ← hηmap]
    exact hfixfr (η 0) (hηnorm 0) (by change 1 - ρ u0 = 1; rw [hρ0]; norm_num)
  have hs1D : src 1 ∈ frontier D := by
    rw [← hθ1, ← hηmap]
    exact hfixfr (η 1) (hηnorm 1) (by change 1 - ρ u1 = 1; rw [hρ1]; norm_num)
  have hsrcD : ∀ t, t ≠ 0 → t ≠ 1 → src t ∈ interior D := by
    intro t ht0 ht1
    by_cases hxint : src t ∈ interior E
    · exact interior_mono hED hxint
    have hxfr : src t ∈ frontier E := by
      rw [P.closed.frontier_eq]; exact ⟨(hsrcmem t).2, hxint⟩
    let u := q.equiv.symm ⟨src t, P'.closed.frontier_subset (hEfr' ▸ hxfr)⟩
    have hx : q.map u = src t := congrArg Subtype.val (q.equiv.apply_symm_apply _)
    have hun : ‖u.1‖ = 1 := by
      apply (q.boundary _).mp
      change q.map u ∈ frontier E'
      rw [hx, hEfr']; exact hxfr
    rw [← hx]
    exact hinside u hun (by change 1 - ρ u.1 < 1; linarith [hsrcpos t ht0 ht1 u hun hx hxfr])
  let Φ := radialDisk l hlc hl hu
  have hΦval : ∀ t, (Φ (η t)).1 = (1 - ρ (η t).1) • (η t).1 := by
    intro t
    change l ((η t).1 / (‖(η t).1‖ : ℂ)) • (η t).1 = _
    rw [hηnorm, Complex.ofReal_one, div_one]
  let β : C(unitInterval, Space) := q.map.comp (Φ.comp η)
  have hβinj : Function.Injective β := q.injective.comp
    ((radialDisk_injective l hlc hl hu).comp hηinj)
  have hβD : Set.range β ⊆ frontier D := by
    rintro x ⟨t, rfl⟩
    exact hboundary (η t) (hηnorm t)
  have hβ0 : β 0 = src 0 := by
    have he : Φ (η 0) = η 0 := by
      apply Subtype.ext
      rw [hΦval]
      change (1 - ρ u0) • u0 = u0
      rw [hρ0]; simp only [sub_zero, one_smul]
    change q.map (Φ (η 0)) = _
    rw [he, hηmap, hθ0]
  have hβ1 : β 1 = src 1 := by
    have he : Φ (η 1) = η 1 := by
      apply Subtype.ext
      rw [hΦval]
      change (1 - ρ u1) • u1 = u1
      rw [hρ1]; simp only [sub_zero, one_smul]
    change q.map (Φ (η 1)) = _
    rw [he, hηmap, hθ1]
  have hβavoid : ∀ t, t ≠ 0 → t ≠ 1 → β t ∉ b.1 ∪ C ∪ Tᶜ := by
    intro t ht0 ht1
    have hp := hθpos t ht0 ht1
    obtain ⟨hnon, hcap, hA, hB, hN, hK, hM, -, -⟩ :=
      shrinkBudget_bounds A B K N M Θ u0 u1 (η t).1
    have hΘ0 : Metric.infDist (η t).1 Θ = 0 := Metric.infDist_zero_of_mem ⟨t, rfl⟩
    rw [hΘ0, add_zero] at hK hM
    have hβnotE : β t ∉ E := by
      have hn : ‖(Φ (η t)).1‖ < 1 := by
        change ‖radial l (η t).1‖ < 1
        rw [radial_norm hl, hηnorm, Complex.ofReal_one, div_one, mul_one]
        change 1 - ρ (η t).1 < 1
        linarith
      have hi := (q.inside _).mpr hn
      rw [hEint'] at hi
      exact hi
    rintro ((hxb | hxC) | hxT)
    · have hm : (Φ (η t)).1 ∈ B := coordinateObstacle_mem q _
        (subset_closure ⟨hxb, hβnotE⟩)
      rw [hΦval] at hm
      exact boundary_smul_avoids (hηnorm t) hp (by linarith) hB hm
    · have hm : (Φ (η t)).1 ∈ K := coordinateObstacle_mem q _ hxC
      rw [hΦval] at hm
      exact boundary_smul_avoids (hηnorm t) hp (by linarith) hK hm
    · have hm : (Φ (η t)).1 ∈ M := coordinateObstacle_mem q _ hxT
      rw [hΦval] at hm
      exact boundary_smul_avoids (hηnorm t) hp (by linarith) hM hm
  have hβT : Set.range β ⊆ T := by
    rintro x ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · rw [ht0, hβ0, ← hθ0]; exact hθT ⟨0, rfl⟩
    by_cases ht1 : t = 1
    · rw [ht1, hβ1, ← hθ1]; exact hθT ⟨1, rfl⟩
    by_contra hx
    exact hβavoid t ht0 ht1 (Or.inr hx)
  exact ⟨D, PD, hED, hDU, haD, hs0D, hs1D, hsrcD,
    β, hβinj, hβD, hβ0, hβ1, hβT,
    fun t ht0 ht1 hx ↦ hβavoid t ht0 ht1 (Or.inl hx)⟩

end Topo.PLBigonSurgery.G2
