import Topo.PLBigonSurgeryTwoArcs

/-!
# Local two-sidedness along a common boundary arc

If two closed disk patches `D1`, `D2` meet exactly in a set `Λ` lying in both boundary circles, then
every point of `Λ` away from the remaining boundary pieces is an interior point of `D1 ∪ D2`.
Proof: in the chart of the complementary disk of `D1`, a small half ball is preconnected, misses the
frontier of `D2`, and meets the interior of `D2`, hence lies inside `D2`.  Only the frozen
Jordan--Schoenflies input is used (through `exists_complement_patch`).
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem ball_inter_inside_preconnected (u0 : ClosedDisc) (ρ : ℝ) :
    IsPreconnected (Metric.ball u0 ρ ∩ discInside) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' (Metric.ball u0 ρ ∩ discInside) =
      Metric.ball u0.1 ρ ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y
    constructor
    · rintro ⟨u, ⟨hd, hn⟩, rfl⟩
      exact ⟨hd, mem_ball_zero_iff.mpr hn⟩
    · rintro ⟨hd, hn⟩
      exact ⟨⟨y, Metric.ball_subset_closedBall hn⟩, ⟨hd, mem_ball_zero_iff.mp hn⟩, rfl⟩
  rw [he]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

theorem mem_interior_union_of_common_arc (hJ : JordanSchoenflies) {D1 D2 : Set Space}
    (P1 : DiskPatch D1) (P2 : DiskPatch D2) {Λ M1 M2 : Set Space}
    (hF1 : frontier D1 = Λ ∪ M1) (hF2 : frontier D2 = Λ ∪ M2) (hD : D1 ∩ D2 = Λ)
    (hM1 : IsClosed M1) (hM2 : IsClosed M2) {x : Space} (hx : x ∈ Λ) (hxM1 : x ∉ M1)
    (hxM2 : x ∉ M2) : x ∈ interior (D1 ∪ D2) := by
  obtain ⟨E, ⟨P1'⟩, hE, hEint, hEfr⟩ := exists_complement_patch hJ P1
  have hΛ1 : Λ ⊆ frontier D1 := by
    rw [hF1]
    exact Set.subset_union_left
  have hΛ2 : Λ ⊆ frontier D2 := by
    rw [hF2]
    exact Set.subset_union_left
  have hxfr1 : x ∈ frontier D1 := hΛ1 hx
  have hxE : x ∈ E := by
    have h := hxfr1
    rw [P1.closed.frontier_eq] at h
    rw [hE]
    exact h.2
  have hD2E : D2 ⊆ E := by
    intro y hy
    rw [hE]
    intro hint
    have hyΛ : y ∈ Λ := hD ▸ ⟨interior_subset hint, hy⟩
    have h := hΛ1 hyΛ
    rw [P1.closed.frontier_eq] at h
    exact h.2 hint
  let ι : ClosedDisc → Space := fun u ↦ (P1'.chart u).1
  have hι : Continuous ι := continuous_subtype_val.comp P1'.chart.continuous
  have hN1 : IsOpen ((M1 ∪ M2)ᶜ) := (hM1.union hM2).isOpen_compl
  have hxN1 : x ∈ (M1 ∪ M2)ᶜ := by
    rintro (h | h)
    · exact hxM1 h
    · exact hxM2 h
  let u0 : ClosedDisc := P1'.chart.symm ⟨x, hxE⟩
  have hιu0 : ι u0 = x := by simp [ι, u0]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hN1.preimage hι) u0
    (by
      change ι u0 ∈ (M1 ∪ M2)ᶜ
      rw [hιu0]
      exact hxN1)
  let V : Set ClosedDisc := Metric.ball u0 ρ
  have hVopen : IsOpen V := Metric.isOpen_ball
  have hVpre : IsPreconnected (V ∩ discInside) := ball_inter_inside_preconnected u0 ρ
  have hVN1 : ∀ u ∈ V, ι u ∈ (M1 ∪ M2)ᶜ := fun u hu ↦ hball hu
  have hin : ∀ u ∈ V ∩ discInside, ι u ∈ D1ᶜ := by
    intro u hu
    have h : ι u ∈ interior E := by
      rw [← P1'.inside]
      exact ⟨_, ⟨u, hu.2, rfl⟩, rfl⟩
    rw [hEint] at h
    exact h
  have hnofr : ∀ u ∈ V ∩ discInside, ι u ∉ frontier D2 := by
    intro u hu hfr
    rw [hF2] at hfr
    rcases hfr with hΛ | hM
    · have : ι u ∈ D1 ∩ D2 := hD ▸ hΛ
      exact hin u hu this.1
    · exact hVN1 u hu.1 (Or.inr hM)
  have hdis : Disjoint (interior D2) D2ᶜ :=
    Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
  have hcover : ι '' (V ∩ discInside) ⊆ interior D2 ∪ D2ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    by_cases hyD : ι u ∈ D2
    · left
      by_contra hn
      exact hnofr u hu (by rw [P2.closed.frontier_eq]; exact ⟨hyD, hn⟩)
    · exact Or.inr hyD
  have hSpre : IsPreconnected (ι '' (V ∩ discInside)) := hVpre.image ι hι.continuousOn
  obtain ⟨N', hN'open, hN'⟩ := P1'.chart.isOpenMap V hVopen |>
    (IsInducing.subtypeVal.isOpen_iff).mp
  have hxN' : x ∈ N' := by
    have hmem : (⟨x, hxE⟩ : E) ∈ P1'.chart '' V :=
      ⟨u0, Metric.mem_ball_self hρ, by simp [u0]⟩
    rw [← hN'] at hmem
    exact hmem
  have hxcl : x ∈ closure (interior D2) := by
    rw [diskPatch_regular P2]
    exact P2.closed.frontier_subset (hΛ2 hx)
  obtain ⟨y, hyN', hyI⟩ := mem_closure_iff.mp hxcl N' hN'open hxN'
  have hyS : y ∈ ι '' (V ∩ discInside) := by
    have hyE : y ∈ E := hD2E (interior_subset hyI)
    have hmem : (⟨y, hyE⟩ : E) ∈ Subtype.val ⁻¹' N' := hyN'
    rw [hN'] at hmem
    obtain ⟨u, huV, hu⟩ := hmem
    by_cases hui : u ∈ discInside
    · exact ⟨u, ⟨huV, hui⟩, congrArg Subtype.val hu⟩
    · exfalso
      have hub : u ∈ discBoundary := by
        have h1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
        exact le_antisymm h1 (not_lt.mp hui)
      have hyfr : y ∈ frontier E := by
        rw [← P1'.boundary]
        exact ⟨_, ⟨u, hub, rfl⟩, congrArg Subtype.val hu⟩
      rw [hEfr] at hyfr
      have hyD1 : y ∈ D1 := P1.closed.frontier_subset hyfr
      have hyΛ : y ∈ Λ := hD ▸ ⟨hyD1, interior_subset hyI⟩
      have := hΛ2 hyΛ
      rw [P2.closed.frontier_eq] at this
      exact this.2 hyI
  have hSsub : ι '' (V ∩ discInside) ⊆ interior D2 := by
    rcases hSpre.subset_or_subset isOpen_interior P2.closed.isOpen_compl hdis hcover with h | h
    · exact h
    · exact absurd (interior_subset hyI) (h hyS)
  have hsub : N' ⊆ D1 ∪ D2 := by
    intro z hz
    by_cases hz1 : z ∈ D1
    · exact Or.inl hz1
    · right
      have hzE : z ∈ E := by
        rw [hE]
        exact fun h ↦ hz1 (interior_subset h)
      have hmem : (⟨z, hzE⟩ : E) ∈ Subtype.val ⁻¹' N' := hz
      rw [hN'] at hmem
      obtain ⟨u, huV, hu⟩ := hmem
      by_cases hui : u ∈ discInside
      · exact interior_subset (hSsub ⟨u, ⟨huV, hui⟩, congrArg Subtype.val hu⟩)
      · exfalso
        have hub : u ∈ discBoundary := by
          have h1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
          exact le_antisymm h1 (not_lt.mp hui)
        have hzfr : z ∈ frontier E := by
          rw [← P1'.boundary]
          exact ⟨_, ⟨u, hub, rfl⟩, congrArg Subtype.val hu⟩
        rw [hEfr] at hzfr
        exact hz1 (P1.closed.frontier_subset hzfr)
  exact mem_interior.mpr ⟨N', hsub, hN'open, hxN'⟩

end Topo.PLBigonSurgery
