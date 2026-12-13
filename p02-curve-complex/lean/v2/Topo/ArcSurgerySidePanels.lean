import Topo.ArcSurgerySideBoundaryStrip

/-! Finite ordered physical panels along raw. No seam compatibility is
assumed: the individual disks and return edges are actually constructed. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Panels
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

structure Panel (s t : unitInterval) where
  disk : Set Space
  patch : DiskPatch disk
  edge : C(unitInterval, Space)
  edge_injective : Function.Injective edge
  start : edge 0 = D.raw.param s
  finish : edge 1 = D.raw.param t
  raw_meet : D.raw.carrier ∩ disk = D.raw.param '' Set.Icc s t
  frontier : frontier disk = D.raw.param '' Set.Icc s t ∪ Set.range edge
  meet : (D.raw.param '' Set.Icc s t) ∩ Set.range edge = {D.raw.param s, D.raw.param t}
  free : Disjoint a.toArc.interior (interior disk)
  edge_raw_free : Disjoint (Set.range edge \ {D.raw.param s, D.raw.param t}) D.raw.carrier
  edge_old_free : Disjoint (Set.range edge \ {D.raw.param s, D.raw.param t}) a.toArc.interior

theorem panel_of_local_side (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {x : Space} (p : Global.SideAt D.raw.carrier a.toArc.interior x)
    {s t : unitInterval} (hst : s < t)
    (hsource : D.raw.param '' Set.Icc s t ⊆ p.neighborhood) : Nonempty (Panel D s t) := by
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
  have hψ0 : ψ 0 = D.raw.param s := by change D.raw.param (affI s t 0) = _; rw [affI_zero]
  have hψ1 : ψ 1 = D.raw.param t := by change D.raw.param (affI s t 1) = _; rw [affI_one]
  have hψfront : Set.range ψ ⊆ frontier p.disk := by
    rw [hψimage]
    rintro y ⟨u, hu, rfl⟩
    exact p.boundary ⟨Set.mem_range_self u, hsource ⟨u, hu, rfl⟩⟩
  obtain ⟨K, PK, μ, _, hKU, hKI, hψK, hmeetP, hμ, hμ0, hμ1, hmeet, hfront, hμi⟩ :=
    BoundaryStrip.exists_panel hJ p.patch hψ hψfront p.open_neighborhood
      (hψimage ▸ hsource)
  rw [hψimage, hψ0, hψ1] at hmeet
  rw [hψ0, hψ1] at hμi
  rw [hψimage] at hfront hmeetP
  have hrawK : D.raw.carrier ∩ K = D.raw.param '' Set.Icc s t := by
    apply Set.Subset.antisymm
    · rintro y ⟨hyr, hyK⟩
      exact hmeetP ▸ ⟨hyK, p.boundary ⟨hyr, hKU hyK⟩⟩
    · intro y hy
      have hyψ : y ∈ Set.range ψ := hψimage.symm ▸ hy
      obtain ⟨u, _, hu⟩ := hy
      exact ⟨⟨u, hu⟩, PK.closed.frontier_subset (hψK hyψ)⟩
  have hedgeRaw : Disjoint (Set.range μ \ {D.raw.param s, D.raw.param t}) D.raw.carrier := by
    apply Set.disjoint_left.mpr
    rintro y ⟨hyμ, hn⟩ hyr
    have hyK : y ∈ K := PK.closed.frontier_subset (by rw [hfront]; exact Or.inr hyμ)
    have hysrc : y ∈ D.raw.param '' Set.Icc s t := hrawK ▸ ⟨hyr, hyK⟩
    exact hn (hmeet ▸ ⟨hysrc, hyμ⟩)
  exact ⟨{
    disk := K
    patch := PK
    edge := μ
    edge_injective := hμ
    start := hμ0.trans hψ0
    finish := hμ1.trans hψ1
    raw_meet := hrawK
    frontier := hfront
    meet := hmeet
    free := p.avoids.mono_right hKI
    edge_raw_free := hedgeRaw
    edge_old_free := p.avoids.symm.mono_left hμi }⟩

theorem partition_covers (t : ℕ → unitInterval) (ht0 : t 0 = 0)
    {N : ℕ} (hN : 0 < N) (htN : t N = 1) :
    ∀ u : unitInterval, ∃ n < N, t n ≤ u ∧ u ≤ t (n + 1) := by
  intro u
  have hex : ∃ k : ℕ, k ≤ N ∧ u ≤ t k := ⟨N, le_rfl, by rw [htN]; exact u.2.2⟩
  let k := Nat.find hex
  have hk : k ≤ N ∧ u ≤ t k := Nat.find_spec hex
  by_cases hk0 : k = 0
  · have hu0 : u = 0 := le_antisymm (by simpa [hk0, ht0] using hk.2) u.2.1
    refine ⟨0, hN, ?_, ?_⟩
    · rw [ht0, hu0]
    · rw [hu0]
      exact (t (0 + 1)).2.1
  · have hmin : ¬ (k - 1 ≤ N ∧ u ≤ t (k - 1)) := Nat.find_min hex (by omega)
    refine ⟨k - 1, by omega, (lt_of_not_ge (fun h ↦ hmin ⟨by omega, h⟩)).le, ?_⟩
    have he : k - 1 + 1 = k := by omega
    rw [he]
    exact hk.2

/-- A finite ordered partition reaches the far raw end, covers every raw
parameter, and supplies actual old-free panels on all nonconstant pieces. -/
theorem exists_ordered_panels (ht : RelativeTameness) (hJ : JordanSchoenflies)
    (hf : FiniteCrossings a.toArc β) (hne : D.raw.first ≠ D.raw.last) :
    ∃ t : ℕ → unitInterval, ∃ N : ℕ, 0 < N ∧ t 0 = 0 ∧ t N = 1 ∧ Monotone t ∧
      (∀ u : unitInterval, ∃ n < N, t n ≤ u ∧ u ≤ t (n + 1)) ∧
      ∀ n < N, t n < t (n + 1) → Nonempty (Panel D (t n) (t (n + 1))) := by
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
  refine ⟨t, N, hN, ht0, htN, hmono, partition_covers t ht0 hN htN, ?_⟩
  intro n _ hlt
  obtain ⟨x, hx⟩ := hsub n
  apply panel_of_local_side D hJ hne (p x) hlt
  rintro y ⟨u, hu, rfl⟩
  exact hx hu

end Topo.MarkedSphere.ArcSurgeryTaskSide.Panels
