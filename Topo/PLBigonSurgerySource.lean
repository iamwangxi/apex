import Topo.PLBigonSurgeryCollar3
import Topo.PLBigonSurgeryExitsMain
import Topo.PLBigonSurgeryFinitePL

/-!
# The disk around `a ∩ E` and the source arc

* `exists_source_disk`: a notched collar `D ⊇ E` inside any open `U ⊇ E` with `a ∩ D = a ∩ E`,
  the two exit points on the frontier of `D`, and the interior points of the sub-arc inside the
  interior of `D`.
* `source_properArc`: the sub-arc of `a` through the disk chart of `D` is a proper disk arc.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

theorem exists_source_disk (hJ : JordanSchoenflies) {a : Arc} (w : SegmentWitness a.1)
    {E : Set Space} (P : DiskPatch E) {t0 t1 : unitInterval}
    (hZE : a.1 ∩ E = w.param '' Set.Icc t0 t1)
    (hcl : closure (a.1 \ E) ∩ E ⊆ {w.param t0, w.param t1})
    (hf0 : w.param t0 ∈ frontier E) (hf1 : w.param t1 ∈ frontier E)
    (ht01 : t0 < t1)
    (hiso0 : ∃ ε : unitInterval, t0 < ε ∧ ∀ t, t0 < t → t < ε → w.param t ∈ interior E)
    (hiso1 : ∃ ε : unitInterval, ε < t1 ∧ ∀ t, ε < t → t < t1 → w.param t ∈ interior E)
    {U : Set Space} (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ D : Set Space, Nonempty (DiskPatch D) ∧ E ⊆ D ∧ D ⊆ U ∧ w.param t0 ∈ frontier D ∧
      w.param t1 ∈ frontier D ∧ a.1 ∩ D = a.1 ∩ E ∧
      ∀ t, t0 < t → t < t1 → w.param t ∈ interior D := by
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
    exists_notched_collar_fr hJ P hf0 hf1 hG0 hG1 hs0G hs1G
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
  obtain ⟨D, hDp, hED, hDV, hs0D, hs1D, hDN0, hDN1, hfrD⟩ := hcol _ hV hEV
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
  refine ⟨D, ⟨PD⟩, hED, fun x hx ↦ (hDV hx).1, hs0D, hs1D, haD, ?_⟩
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

/-- Affine parametrization of `[the integration,the integration]` by the unit interval. -/
def affI (t0 t1 : unitInterval) (s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * t0 + (s : ℝ) * t1, by
    have h0 := s.2.1
    have h1 := s.2.2
    have a0 := t0.2.1
    have a1 := t0.2.2
    have b0 := t1.2.1
    have b1 := t1.2.2
    have e1 : 0 ≤ (1 - (s : ℝ)) * t0 := mul_nonneg (by linarith) a0
    have e2 : 0 ≤ (s : ℝ) * t1 := mul_nonneg h0 b0
    exact add_nonneg e1 e2, by
    have h0 := s.2.1
    have h1 := s.2.2
    have a1 := t0.2.2
    have b1 := t1.2.2
    have e1 : (1 - (s : ℝ)) * t0 ≤ (1 - (s : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left a1 (by linarith)
    have e2 : (s : ℝ) * t1 ≤ (s : ℝ) * 1 := mul_le_mul_of_nonneg_left b1 h0
    linarith⟩

theorem affI_val (t0 t1 s : unitInterval) :
    ((affI t0 t1 s : unitInterval) : ℝ) = (1 - (s : ℝ)) * t0 + (s : ℝ) * t1 := rfl

theorem affI_zero (t0 t1 : unitInterval) : affI t0 t1 0 = t0 := by
  apply Subtype.ext
  rw [affI_val]
  simp

theorem affI_one (t0 t1 : unitInterval) : affI t0 t1 1 = t1 := by
  apply Subtype.ext
  rw [affI_val]
  simp

theorem affI_continuous (t0 t1 : unitInterval) : Continuous (affI t0 t1) := by
  apply Continuous.subtype_mk
  fun_prop

theorem affI_mem_Icc {t0 t1 : unitInterval} (h : t0 ≤ t1) (s : unitInterval) :
    affI t0 t1 s ∈ Set.Icc t0 t1 := by
  have h' : (t0 : ℝ) ≤ t1 := h
  have h0 := s.2.1
  have h1 := s.2.2
  constructor
  · show (t0 : ℝ) ≤ (1 - (s : ℝ)) * t0 + (s : ℝ) * t1
    nlinarith
  · show (1 - (s : ℝ)) * t0 + (s : ℝ) * t1 ≤ (t1 : ℝ)
    nlinarith

theorem affI_injective {t0 t1 : unitInterval} (h : t0 < t1) : Function.Injective (affI t0 t1) := by
  intro s s' hss
  have h1 : (1 - (s : ℝ)) * t0 + (s : ℝ) * t1 = (1 - (s' : ℝ)) * t0 + (s' : ℝ) * t1 :=
    congrArg Subtype.val hss
  have h' : (t0 : ℝ) < t1 := h
  apply Subtype.ext
  have : ((s : ℝ) - s') * ((t1 : ℝ) - t0) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · linarith

theorem affI_lt {t0 t1 : unitInterval} (h : t0 < t1) {s : unitInterval} (hs0 : 0 < s)
    (hs1 : s < 1) : t0 < affI t0 t1 s ∧ affI t0 t1 s < t1 := by
  have h' : (t0 : ℝ) < t1 := h
  have h0 : (0 : ℝ) < s := hs0
  have h1 : (s : ℝ) < 1 := hs1
  constructor
  · show (t0 : ℝ) < (1 - (s : ℝ)) * t0 + (s : ℝ) * t1
    nlinarith
  · show (1 - (s : ℝ)) * t0 + (s : ℝ) * t1 < (t1 : ℝ)
    nlinarith

theorem affI_surj {t0 t1 : unitInterval} (h : t0 < t1) {t : unitInterval} (ht : t ∈ Set.Icc t0 t1) :
    ∃ s, affI t0 t1 s = t := by
  have h' : (t0 : ℝ) < t1 := h
  have hl : (t0 : ℝ) ≤ t := ht.1
  have hr : (t : ℝ) ≤ t1 := ht.2
  refine ⟨⟨((t : ℝ) - t0) / ((t1 : ℝ) - t0), ?_, ?_⟩, ?_⟩
  · apply div_nonneg <;> linarith
  · rw [div_le_one (by linarith)]
    linarith
  · apply Subtype.ext
    rw [affI_val]
    show (1 - ((t : ℝ) - t0) / ((t1 : ℝ) - t0)) * t0 + ((t : ℝ) - t0) / ((t1 : ℝ) - t0) * t1 = t
    have hne : ((t1 : ℝ) - t0) ≠ 0 := by linarith
    field_simp
    ring

theorem complexDiscEquiv_norm (z : GenusTwo.Disk) :
    ‖(DiskArc.Patch.complexDiscEquiv z).1‖ = ‖z.1‖ := by
  change ‖Complex.orthonormalBasisOneI.repr z.1‖ = _
  exact LinearIsometryEquiv.norm_map _ _

theorem source_properArc {a : Arc} (w : SegmentWitness a.1) {D : Set Space} (P : DiskPatch D)
    {t0 t1 : unitInterval} (ht01 : t0 < t1) (hsub : w.param '' Set.Icc t0 t1 ⊆ D)
    (hfr0 : w.param t0 ∈ frontier D) (hfr1 : w.param t1 ∈ frontier D)
    (hint : ∀ t, t0 < t → t < t1 → w.param t ∈ interior D) :
    ∃ src : ProperDiskArc,
      Subtype.val '' (P.chart '' Set.range src.param) = w.param '' Set.Icc t0 t1 ∧
      (P.chart (src.param 0)).1 = w.param t0 ∧ (P.chart (src.param 1)).1 = w.param t1 := by
  let q := DiskArc.Patch.patchCoordinates P
  let σ : unitInterval → D := fun s ↦
    ⟨w.param (affI t0 t1 s), hsub ⟨_, affI_mem_Icc ht01.le s, rfl⟩⟩
  have hσc : Continuous σ :=
    (w.continuous.comp (affI_continuous t0 t1)).subtype_mk _
  let z : unitInterval → GenusTwo.Disk := fun s ↦ q.equiv.symm (σ s)
  have hzc : Continuous z := q.equiv.symm.continuous.comp hσc
  have hqz : ∀ s, q.equiv (z s) = σ s := fun s ↦ q.equiv.apply_symm_apply (σ s)
  let pm : C(unitInterval, ClosedDisc) :=
    ⟨fun s ↦ DiskArc.Patch.complexDiscEquiv (z s),
      DiskArc.Patch.complexDiscEquiv.continuous.comp hzc⟩
  have hchart : ∀ s, (P.chart (pm s)).1 = w.param (affI t0 t1 s) := by
    intro s
    have h := hqz s
    exact congrArg Subtype.val h
  have hinj : Function.Injective pm := by
    intro s s' h
    have h1 : z s = z s' := DiskArc.Patch.complexDiscEquiv.injective h
    have h2 : σ s = σ s' := by rw [← hqz s, ← hqz s', h1]
    have h3 : w.param (affI t0 t1 s) = w.param (affI t0 t1 s') := congrArg Subtype.val h2
    exact affI_injective ht01 (w.injective h3)
  have hbd : ∀ s, pm s ∈ discBoundary ↔ s = 0 ∨ s = 1 := by
    intro s
    have h1 : pm s ∈ discBoundary ↔ w.param (affI t0 t1 s) ∈ frontier D := by
      change ‖(DiskArc.Patch.complexDiscEquiv (z s)).1‖ = 1 ↔ _
      rw [complexDiscEquiv_norm]
      have h2 := q.boundary (z s)
      rw [hqz s] at h2
      exact h2.symm
    rw [h1]
    constructor
    · intro hfr
      by_contra hnot
      push Not at hnot
      have hs0 : 0 < s := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hnot.1)
      have hs1 : s < 1 := lt_of_le_of_ne unitInterval.le_one' hnot.2
      obtain ⟨hl, hr⟩ := affI_lt ht01 hs0 hs1
      exact hfr.2 (hint _ hl hr)
    · rintro (rfl | rfl)
      · rw [affI_zero]; exact hfr0
      · rw [affI_one]; exact hfr1
  refine ⟨⟨pm, hinj, hbd⟩, ?_, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact ⟨affI t0 t1 s, affI_mem_Icc ht01.le s, (hchart s).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs⟩ := affI_surj ht01 ht
      exact ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, by rw [hchart s, hs]⟩
  · rw [hchart 0, affI_zero]
  · rw [hchart 1, affI_one]

end Topo.PLBigonSurgery
