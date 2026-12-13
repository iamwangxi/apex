import Topo.ArcSurgerySideBand

/-! Actual positive-width bands on every nonconstant raw subdivision piece.
The start and finish normal curves remain nonconstant throughout. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.PositiveBands
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

structure Data (s t : unitInterval) where
  map : C(Rectangle, Space)
  injective : Function.Injective map
  base : ∀ u, map (u, 0) = D.raw.param (affI s t u)
  raw_exact : D.raw.carrier ∩ Set.range map = D.raw.param '' Set.Icc s t
  raw_bottom : D.raw.carrier ∩ Set.range map ⊆ map '' RectSeam.bottom
  old_off_bottom : Disjoint a.toArc.interior (map '' RectSeam.offBottom)

theorem of_local_side (hne : D.raw.first ≠ D.raw.last) {s t : unitInterval} (hst : s < t)
    {x : Space} (P : Global.SideAt D.raw.carrier a.toArc.interior x)
    (hsource : D.raw.param '' Set.Icc s t ⊆ P.neighborhood) : Nonempty (Data D s t) := by
  let ψ : C(unitInterval, Space) :=
    ⟨fun u ↦ D.raw.param (affI s t u), D.raw.param.continuous.comp (affI_continuous s t)⟩
  have hψ : Function.Injective ψ := (D.raw.segment hne).injective.comp (affI_injective hst)
  have hψimage : Set.range ψ = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨u, rfl⟩
      exact ⟨affI s t u, affI_mem_Icc hst.le u, rfl⟩
    · rintro y ⟨u, hu, rfl⟩
      obtain ⟨v, hv⟩ := affI_surj hst hu
      exact ⟨v, by change D.raw.param (affI s t v) = D.raw.param u; rw [hv]⟩
  have hψP : Set.range ψ ⊆ D.raw.carrier ∩ P.neighborhood := by
    rw [hψimage]
    rintro y ⟨u, hu, rfl⟩
    exact ⟨Set.mem_range_self u, hsource ⟨u, hu, rfl⟩⟩
  obtain ⟨f, hfi, hbase, _, hR, hA, hraw⟩ := Band.exists_band_of_side P hψ hψP
  rw [hψimage] at hraw
  exact ⟨⟨f, hfi, hbase, hraw, hR, hA⟩⟩

theorem normal_injective {s t : unitInterval} (B : Data D s t) (c : unitInterval) :
    Function.Injective (RectSeam.fiber B.map c) := RectSeam.fiber_injective B.injective c

theorem normal_free {s t : unitInterval} (B : Data D s t) (c : unitInterval)
    {d : unitInterval} (hd : d ≠ 0) :
    RectSeam.fiber B.map c d ∉ D.raw.carrier ∧
      RectSeam.fiber B.map c d ∉ a.toArc.interior := by
  constructor
  · intro hraw
    obtain ⟨q, hq, he⟩ := B.raw_bottom ⟨hraw, Set.mem_range_self (c, d)⟩
    have hp : q = (c, d) := B.injective he
    exact hd ((congrArg (fun p : Rectangle ↦ p.2) hp).symm.trans (show q.2 = 0 from hq.2))
  · intro hold
    exact Set.disjoint_left.mp B.old_off_bottom hold ⟨(c, d), hd, rfl⟩

theorem full_portion (f : C(Rectangle, Space)) : RectSeam.portion f 0 1 = Set.range f := by
  apply Set.Subset.antisymm
  · rintro y ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  · rintro y ⟨p, hp⟩
    exact ⟨p, ⟨p.1.2, Set.mem_univ _⟩, hp⟩

theorem Data.disk_side (hJ : JordanSchoenflies) {s t : unitInterval} (B : Data D s t) :
    Nonempty (DiskPatch (Set.range B.map)) ∧
      D.raw.carrier ∩ Set.range B.map ⊆ frontier (Set.range B.map) ∧
      Disjoint a.toArc.interior (interior (Set.range B.map)) := by
  have h01 : (0 : unitInterval) < 1 := by norm_num
  have hP := (RectSeam.portion_geometry hJ B.map B.injective h01).1
  have hR := RectSeam.raw_on_frontier hJ B.map B.injective B.raw_bottom h01
  have hA := RectSeam.avoids_interior hJ B.map B.injective B.old_off_bottom h01
  rw [full_portion] at hP hR hA
  exact ⟨hP, hR, hA⟩

/-- This supplies the whole finite band family from the approved inputs.
No common-coordinate or seam-matching provider is a premise. -/
theorem exists_ordered_bands (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last) :
    ∃ t : ℕ → unitInterval, ∃ N : ℕ, 0 < N ∧ t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      (∀ u : unitInterval, ∃ n < N, t n ≤ u ∧ u ≤ t (n + 1)) ∧
      ∀ n < N, t n < t (n + 1) → Nonempty (Data D (t n) (t (n + 1))) := by
  classical
  obtain ⟨p, _, _⟩ := Global.exists_finite_side_cover D ht hJ hf hne
  let c : D.raw.carrier → Set unitInterval := fun x ↦ D.raw.param ⁻¹' (p x).neighborhood
  have hc : ∀ x, IsOpen (c x) := fun x ↦ (p x).open_neighborhood.preimage D.raw.param.continuous
  have hcov : Set.univ ⊆ ⋃ x, c x := by
    intro u _
    exact Set.mem_iUnion.mpr ⟨⟨D.raw.param u, Set.mem_range_self u⟩,
      (p ⟨D.raw.param u, Set.mem_range_self u⟩).mem_neighborhood⟩
  obtain ⟨t, ht0, hmono, ⟨N, hstop⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc hcov
  have htN : t N = 1 := hstop N le_rfl
  have hN : 0 < N := Nat.pos_of_ne_zero (by
    intro he
    have hh := htN
    rw [he, ht0] at hh
    exact zero_ne_one hh)
  refine ⟨t, N, hN, ht0, htN, hmono, Panels.partition_covers t ht0 hN htN, ?_⟩
  intro n _ hlt
  obtain ⟨x, hx⟩ := hsub n
  apply of_local_side D hne hlt (p x)
  rintro y ⟨u, hu, rfl⟩
  exact hx hu

end Topo.MarkedSphere.ArcSurgeryTaskSide.PositiveBands
