import Topo.PLBigonSurgeryCollar4
import Topo.PLBigonSurgerySource
import Topo.PLBigonSurgeryParallel

/-!
# Assembly of the thin disk from the remaining explicit-geometry datum

`RSideArc` is the single remaining geometric obligation: an embedded interval `θ` in the frontier of
`E = W ∪ K_p ∪ K_q` joining the two exit points of `a`, lying in the tube `T` and away from the legs of
`b`.  `interiorThinDisk_of_rsideArc` proves `InteriorThinDisk` from the Jordan--Schoenflies input and
this datum, using only the lemmas proved in this development.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem arc_isClosed (b : Arc) : IsClosed b.1 := by
  have hb : Nonempty (SegmentWitness b.1) ∨ Nonempty (CircleWitness b.1) := b.2
  rcases hb with h | h
  · have hw : IsClosed (Set.range (h.some).param) :=
      (isCompact_range (h.some).continuous).isClosed
    rwa [(h.some).image] at hw
  · have hw : IsClosed (Set.range (h.some).param) :=
      (isCompact_range (h.some).continuous).isClosed
    rwa [(h.some).image] at hw

/-- An embedded interval in `frontier E` from `s0` to `s1`, inside `T` and away from the legs of
`b` (the closure of `b ∖ E`), with the end points off `b`. -/
def RSideArc (E : Set Space) (b : Arc) (T : Set Space) (s0 s1 : Space) : Prop :=
  ∃ θ : C(unitInterval, Space), Function.Injective θ ∧ Set.range θ ⊆ frontier E ∧
    θ 0 = s0 ∧ θ 1 = s1 ∧ Set.range θ ⊆ T ∧ Disjoint (Set.range θ) (closure (b.1 \ E)) ∧
    s0 ∉ b.1 ∧ s1 ∉ b.1

/-- The explicit-geometry obligation, quantified over the corner data. -/
def RSideArcDatum : Prop :=
  ∀ (a b : Arc), FiniteCrossings a b → ∀ (W : EmptyBigon a b), InteriorBigon W →
    ∀ (Fp Fq : C(GenusTwo.Disk, Space)) (E : Set Space),
      CornerChart W Fp → CornerChart W Fq → Disjoint (Set.range Fp) (Set.range Fq) →
      E = W.carrier ∪ closure (Fp '' pacRegion) ∪ closure (Fq '' pacRegion) →
      ∀ (w : SegmentWitness a.1) (t0 t1 : unitInterval), t0 < t1 →
        a.1 ∩ E = w.param '' Set.Icc t0 t1 →
        w.param t0 ∈ frontier E → w.param t1 ∈ frontier E →
        ∀ T : Set Space, IsOpen T → Set.range W.right ⊆ T → Set.range Fp ⊆ T →
          Set.range Fq ⊆ T → RSideArc E b T (w.param t0) (w.param t1)

theorem exists_source_disk_arc (hJ : JordanSchoenflies) {a : Arc} (w : SegmentWitness a.1)
    {E : Set Space} (P : DiskPatch E) {t0 t1 : unitInterval}
    (hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1)
    (hcl : closure (a.1 \ E) ∩ E ⊆ {w.param t0, w.param t1})
    (hf0 : w.param t0 ∈ frontier E) (hf1 : w.param t1 ∈ frontier E)
    (ht01 : t0 < t1)
    (hiso0 : ∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E)
    (hiso1 : ∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E)
    {U : Set Space} (hU : IsOpen U) (hEU : E ⊆ U)
    {θ : C(unitInterval, Space)} (hθ : Function.Injective θ) (hθE : Set.range θ ⊆ frontier E)
    (hθ0 : θ 0 = w.param t0) (hθ1 : θ 1 = w.param t1)
    {O G : Set Space} (hO : IsOpen O) (hG : IsOpen G) (hθG : Set.range θ ⊆ G) (hGO : G \ E ⊆ O)
    (hs0O : w.param t0 ∈ O) (hs1O : w.param t1 ∈ O) :
    ∃ D : Set Space, Nonempty (DiskPatch D) ∧ E ⊆ D ∧ D ⊆ U ∧ w.param t0 ∈ frontier D ∧
      w.param t1 ∈ frontier D ∧ a.1 ∩ D = a.1 ∩ E ∧
      (∀ t, t0 < t → t < t1 → w.param t ∈ interior D) ∧
      ∃ β : C(unitInterval, Space), Function.Injective β ∧ Set.range β ⊆ frontier D ∧
        β 0 = w.param t0 ∧ β 1 = w.param t1 ∧ Set.range β ⊆ O := by
  obtain ⟨ε0, hε0, hiso0'⟩ := hiso0
  obtain ⟨ε1, hε1, hiso1'⟩ := hiso1
  have hG0 : IsOpen (w.param '' Set.Icc ε0 1)ᶜ :=
    ((isCompact_Icc.image w.continuous).isClosed).isOpen_compl
  have hG1 : IsOpen (w.param '' Set.Icc 0 ε1)ᶜ :=
    ((isCompact_Icc.image w.continuous).isClosed).isOpen_compl
  have hs0G : w.param t0 ∈ (w.param '' Set.Icc ε0 1)ᶜ := by
    intro h
    have := (mem_Icc_of_image w h).1
    exact absurd hε0 (not_lt.mpr this)
  have hs1G : w.param t1 ∈ (w.param '' Set.Icc 0 ε1)ᶜ := by
    intro h
    have := (mem_Icc_of_image w h).2
    exact absurd hε1 (not_lt.mpr this)
  obtain ⟨N0, N1, hN0, hN1, hs0N, hs1N, hcol⟩ :=
    exists_notched_collar_arc hJ P hf0 hf1 hG0 hG1 hs0G hs1G hθ hθE hθ0 hθ1 hO hG hθG hGO hs0O hs1O
  set Z' : Set Space := closure (a.1 \ E) \ (N0 ∪ N1) with hZ'
  have hZ'c : IsClosed Z' := isClosed_closure.sdiff (hN0.union hN1)
  have hV : IsOpen (U ∩ Z'ᶜ) := hU.inter hZ'c.isOpen_compl
  have hEV : E ⊆ U ∩ Z'ᶜ := by
    intro x hx
    refine ⟨hEU hx, ?_⟩
    rintro ⟨hxcl, hxN⟩
    rcases hcl ⟨hxcl, hx⟩ with rfl | rfl
    · exact hxN (Or.inl hs0N)
    · exact hxN (Or.inr hs1N)
  obtain ⟨D, hDp, hED, hDV, hs0D, hs1D, hDN0, hDN1, hfrD, β, hβi, hβD, hβ0, hβ1, hβO⟩ :=
    hcol _ hV hEV
  obtain ⟨PD⟩ := hDp
  have haD : a.1 ∩ D = a.1 ∩ E := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxa, hxD⟩
      by_contra hxE
      have hxcl : x ∈ closure (a.1 \ E) := subset_closure ⟨hxa, fun h ↦ hxE ⟨hxa, h⟩⟩
      have hxV := hDV hxD
      have hxN : x ∈ N0 ∪ N1 := by
        by_contra hnot
        exact hxV.2 ⟨hxcl, hnot⟩
      rcases hxN with h | h
      · exact hxE ⟨hxa, hDN0 ⟨hxD, h⟩⟩
      · exact hxE ⟨hxa, hDN1 ⟨hxD, h⟩⟩
    · rintro x ⟨hxa, hxE⟩
      exact ⟨hxa, hED hxE⟩
  refine ⟨D, ⟨PD⟩, hED, fun x hx ↦ (hDV hx).1, hs0D, hs1D, haD, ?_, β, hβi, hβD, hβ0, hβ1, hβO⟩
  intro t htl htr
  have hwE : w.param t ∈ E := by
    have : w.param t ∈ a.1 ∩ E := by
      rw [hZE]
      exact ⟨t, ⟨htl.le, htr.le⟩, rfl⟩
    exact this.2
  have hwD : w.param t ∈ D := hED hwE
  rw [mem_interior_iff_notMem_frontier hwD]
  intro hfr
  have hmem := hfrD ⟨hfr, hwE⟩
  rcases hmem with h | h
  · have htε : t < ε0 := by
      by_contra hnot
      exact h ⟨t, ⟨not_lt.mp hnot, unitInterval.le_one'⟩, rfl⟩
    exact hfr.2 (interior_mono hED (hiso0' t htl htε))
  · have htε : ε1 < t := by
      by_contra hnot
      exact h ⟨t, ⟨unitInterval.nonneg', not_lt.mp hnot⟩, rfl⟩
    exact hfr.2 (interior_mono hED (hiso1' t htε htr))

theorem targetArc_of_parallel {D : Set Space} (P : DiskPatch D) {β : C(unitInterval, Space)}
    (hβ : Function.Injective β) (hβD : Set.range β ⊆ frontier D) {O : Set Space}
    (hO : IsOpen O) (hβO : Set.range β ⊆ O) :
    ∃ tgt : ProperDiskArc, (P.chart (tgt.param 0)).1 = β 0 ∧ (P.chart (tgt.param 1)).1 = β 1 ∧
      Subtype.val '' (P.chart '' Set.range tgt.param) ⊆ O := by
  obtain ⟨γ, hγi, hγb, hγ0, hγ1, hγO⟩ := exists_parallel_arc P hβ hβD hO hβO
  let pm : C(unitInterval, ClosedDisc) :=
    ⟨fun t ↦ DiskArc.Patch.complexDiscEquiv (γ t),
      DiskArc.Patch.complexDiscEquiv.continuous.comp γ.continuous⟩
  have hinj : Function.Injective pm := fun s t h ↦
    hγi (DiskArc.Patch.complexDiscEquiv.injective h)
  have hbd : ∀ t, pm t ∈ discBoundary ↔ t = 0 ∨ t = 1 := by
    intro t
    change ‖(DiskArc.Patch.complexDiscEquiv (γ t)).1‖ = 1 ↔ _
    rw [complexDiscEquiv_norm]
    exact hγb t
  have hchart : ∀ t, (P.chart (pm t)).1 = (DiskArc.Patch.patchCoordinates P).map (γ t) :=
    fun t ↦ rfl
  refine ⟨⟨pm, hinj, hbd⟩, ?_, ?_, ?_⟩
  · rw [hchart, hγ0]
  · rw [hchart, hγ1]
  · rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
    show (P.chart (pm t)).1 ∈ O
    rw [hchart]
    exact hγO t

/-- `InteriorThinDisk` follows from Jordan--Schoenflies and the explicit R-side arc datum. -/
theorem interiorThinDisk_of_rsideArc (hJ : JordanSchoenflies) (hR : RSideArcDatum) :
    InteriorThinDisk := by
  intro a b hab W hW U hU hWU hUm T hT hRT
  have hbc : IsClosed b.1 := arc_isClosed b
  have hp : W.left 0 ∈ U ∩ T :=
    ⟨hWU (left_subset_carrier W ⟨0, rfl⟩), hRT ⟨0, W.start.symm⟩⟩
  have hq : W.left 1 ∈ U ∩ T :=
    ⟨hWU (left_subset_carrier W ⟨1, rfl⟩), hRT ⟨1, W.finish.symm⟩⟩
  obtain ⟨Fp, Fq, hFpi, hFp0, hFpO, hFpm, hFpa, hFpb, hFqi, hFq0, hFqO, hFqm, hFqa, hFqb,
    hdisj⟩ := exists_corner_charts hab W hW (hU.inter hT) hp hq
  obtain ⟨Fp', Fq', E, hCp, hCq, hrp, hrq, ⟨PE⟩, hE, hEint⟩ :=
    exists_bigon_corner_data hJ hab W hFpi hFpa hFpb (Or.inl hFp0) hFqi hFqa hFqb
      (Or.inr hFq0) hdisj
  have hdisj' : Disjoint (Set.range Fp') (Set.range Fq') := by
    rw [hrp, hrq]
    exact hdisj
  have hmp : Disjoint (Set.range Fp') marks := by
    rw [hrp]
    exact hFpm
  have hmq : Disjoint (Set.range Fq') marks := by
    rw [hrq]
    exact hFqm
  obtain ⟨w, t0, t1, ht01, hZE, hcl, hf0, hf1, hiso0, hiso1⟩ :=
    exits_of_corner_data hJ hab W hW hCp hCq hdisj' hmp hmq hE hEint
  have hEU : E ⊆ U := by
    rw [hE]
    refine Set.union_subset (Set.union_subset hWU ?_) ?_
    · intro x hx
      have h1 := closure_pac_subset_range Fp' hx
      rw [hrp] at h1
      exact (hFpO h1).1
    · intro x hx
      have h1 := closure_pac_subset_range Fq' hx
      rw [hrq] at h1
      exact (hFqO h1).1
  have hRp : Set.range Fp' ⊆ T := by
    rw [hrp]
    exact fun x hx ↦ (hFpO hx).2
  have hRq : Set.range Fq' ⊆ T := by
    rw [hrq]
    exact fun x hx ↦ (hFqO hx).2
  obtain ⟨θ, hθi, hθE, hθ0, hθ1, hθT, hθB, hs0b, hs1b⟩ :=
    hR a b hab W hW Fp' Fq' E hCp hCq hdisj' hE w t0 t1 ht01 hZE hf0 hf1 T hT hRT hRp hRq
  have hO : IsOpen (T ∩ b.1ᶜ) := hT.inter hbc.isOpen_compl
  have hG : IsOpen (T ∩ (closure (b.1 \ E))ᶜ) := hT.inter isClosed_closure.isOpen_compl
  have hθG : Set.range θ ⊆ T ∩ (closure (b.1 \ E))ᶜ := fun x hx ↦
    ⟨hθT hx, fun hcl' ↦ Set.disjoint_left.mp hθB hx hcl'⟩
  have hGO : (T ∩ (closure (b.1 \ E))ᶜ) \ E ⊆ T ∩ b.1ᶜ := by
    rintro x ⟨⟨hxT, hxcl⟩, hxE⟩
    exact ⟨hxT, fun hxb ↦ hxcl (subset_closure ⟨hxb, hxE⟩)⟩
  have hs0O : w.param t0 ∈ T ∩ b.1ᶜ := by
    refine ⟨?_, hs0b⟩
    rw [← hθ0]
    exact hθT ⟨0, rfl⟩
  have hs1O : w.param t1 ∈ T ∩ b.1ᶜ := by
    refine ⟨?_, hs1b⟩
    rw [← hθ1]
    exact hθT ⟨1, rfl⟩
  obtain ⟨D, ⟨PD⟩, hED, hDU, hf0D, hf1D, haD, hintD, β, hβi, hβD, hβ0, hβ1, hβO⟩ :=
    exists_source_disk_arc hJ w PE hZE hcl hf0 hf1 ht01 hiso0 hiso1 hU hEU hθi hθE hθ0 hθ1
      hO hG hθG hGO hs0O hs1O
  have hsubD : w.param '' Set.Icc t0 t1 ⊆ D := by
    rw [← hZE]
    exact fun x hx ↦ hED hx.2
  obtain ⟨src, hsrc, hsrc0, hsrc1⟩ := source_properArc w PD ht01 hsubD hf0D hf1D hintD
  obtain ⟨tgt, htg0, htg1, htgO⟩ := targetArc_of_parallel PD hβi hβD hO hβO
  have hpE : W.left 0 ∈ E := by
    rw [hE]
    exact Or.inl (Or.inl (left_subset_carrier W ⟨0, rfl⟩))
  refine ⟨⟨D, PD, hDU, hUm.mono_left hDU, src, tgt, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsrc, ← hZE]
    exact haD.symm
  · exact PD.chart.injective (Subtype.ext (hsrc0.trans (hβ0.symm.trans htg0.symm)))
  · exact PD.chart.injective (Subtype.ext (hsrc1.trans (hβ1.symm.trans htg1.symm)))
  · exact fun x hx ↦ (htgO hx).1
  · exact Set.disjoint_left.mpr (fun x hx hxb ↦ (htgO hx).2 hxb)
  · exact ⟨W.left 0, W.crossing_corner, hED hpE⟩

end Topo.PLBigonSurgery
