import Topo.ArcSurgeryConnectionBatch

/-! Crossing control after realizing disjoint windows. The outside-window
guard is an actual geometric disjointness condition; it is not assumed to
exist for a first cut. Each target crossing has a genuine local chart. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery
variable {ι : Type} {a b β : Arc}
local instance : DecidableEq ι := Classical.decEq ι

theorem targetUnion_crossings (R : ι → PatchReplacement a) (s : Finset ι) :
    (targetUnion R s \ marks) ∩ β.interior =
      ⋃ i ∈ s, ((R i).targetCarrier \ marks) ∩ β.interior := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, mem_targetUnion, Set.mem_iUnion]
  aesop

theorem final_crossings (R : ι → PatchReplacement a) (s : Finset ι)
    (he : b.1 = (a.1 \ patchUnion R s) ∪ targetUnion R s)
    (hguard : Disjoint (a.interior \ patchUnion R s) β.interior) :
    b.interior ∩ β.interior = ⋃ i ∈ s, ((R i).targetCarrier \ marks) ∩ β.interior := by
  rw [crossing_formula he, targetUnion_crossings]
  have hz : (a.interior ∩ β.interior) \ patchUnion R s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, hn⟩
    exact Set.disjoint_left.mp hguard ⟨hx.1, hn⟩ hx.2
  rw [hz, Set.empty_union]

theorem final_finiteCrossings (R : ι → PatchReplacement a) (s : Finset ι)
    (hd : Pairwise (fun i j ↦ Disjoint (R i).disk (R j).disk))
    (he : b.1 = (a.1 \ patchUnion R s) ∪ targetUnion R s)
    (hguard : Disjoint (a.interior \ patchUnion R s) β.interior)
    (hf : ∀ i ∈ s, (((R i).targetCarrier \ marks) ∩ β.interior).Finite)
    (hcharts : ∀ i ∈ s, ∀ x ∈ ((R i).targetCarrier \ marks) ∩ β.interior,
      ∃ C : CarrierCrossingChart (R i).targetCarrier β.1 x,
        Set.range C.map ⊆ interior (R i).disk) : FiniteCrossings b β := by
  have hformula := final_crossings (β := β) R s he hguard
  refine ⟨?_, ?_⟩
  · rw [hformula]
    exact (Finset.finite_toSet s).biUnion (fun i hi ↦ hf i hi)
  · intro x hx
    rw [hformula] at hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨C, hC⟩ := hcharts i hi x hx
    exact C.toCrossesAt hC (final_agrees_on_patch R s hd he hi)

theorem final_avoids (R : ι → PatchReplacement a) (s : Finset ι) {S : Set Space}
    (he : b.1 = (a.1 \ patchUnion R s) ∪ targetUnion R s)
    (haS : Disjoint a.interior S)
    (hTS : ∀ i ∈ s, Disjoint ((R i).targetCarrier \ marks) S) : Disjoint b.interior S := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, hxm⟩ hxS
  rw [he] at hx
  rcases hx with hx | hx
  · exact Set.disjoint_left.mp haS ⟨hx.1, hxm⟩ hxS
  · obtain ⟨i, hi, hx⟩ := (mem_targetUnion R s x).mp hx
    exact Set.disjoint_left.mp (hTS i hi) ⟨hx, hxm⟩ hxS

theorem labelled_crossing_embedding {C D : Set Space} (s : Finset ι)
    (newPoint : ι → Space) (oldPoint : ι ↪ D)
    (he : C = ⋃ i ∈ s, ({newPoint i} : Set Space)) : Nonempty (C ↪ D) := by
  have hex : ∀ x : C, ∃ i, i ∈ s ∧ x.1 = newPoint i := by
    intro x
    have hx : x.1 ∈ ⋃ i ∈ s, ({newPoint i} : Set Space) := he.le x.2
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi, Set.mem_singleton_iff.mp hx⟩
  choose label hlabel hpoint using hex
  exact ⟨{
    toFun x := oldPoint (label x)
    inj' := by
      intro x y he
      have hi := oldPoint.injective he
      exact Subtype.ext ((hpoint x).trans ((congrArg newPoint hi).trans (hpoint y).symm)) }⟩

theorem labelled_omitted_embedding {C D : Set Space} (s : Finset ι)
    (newPoint : ι → Space) (oldPoint : ι ↪ D) {x0 : Space}
    (hold : ∀ i ∈ s, (oldPoint i).1 ≠ x0)
    (he : C = ⋃ i ∈ s, ({newPoint i} : Set Space)) :
    ∃ e : C ↪ D, ∀ x, (e x).1 ≠ x0 := by
  have hex : ∀ x : C, ∃ i, i ∈ s ∧ x.1 = newPoint i := by
    intro x
    have hx : x.1 ∈ ⋃ i ∈ s, ({newPoint i} : Set Space) := he.le x.2
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, hi, Set.mem_singleton_iff.mp hx⟩
  choose label hlabel hpoint using hex
  let e : C ↪ D := {
    toFun x := oldPoint (label x)
    inj' := by
      intro x y he
      have hi := oldPoint.injective he
      exact Subtype.ext ((hpoint x).trans ((congrArg newPoint hi).trans (hpoint y).symm)) }
  exact ⟨e, fun x ↦ hold (label x) (hlabel x)⟩

theorem controlled_window_realization
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (R : ι → PatchReplacement a) (s : Finset ι)
    (hd : Pairwise (fun i j ↦ Disjoint (R i).disk (R j).disk))
    (hguard : Disjoint (a.interior \ patchUnion R s) β.interior)
    (newPoint : ι → Space)
    (hpoint : ∀ i ∈ s, ((R i).targetCarrier \ marks) ∩ β.interior = {newPoint i})
    (hcharts : ∀ i ∈ s, ∃ C : CarrierCrossingChart (R i).targetCarrier β.1 (newPoint i),
      Set.range C.map ⊆ interior (R i).disk) :
    ∃ H : AmbientIsotopy marks,
      FiniteCrossings (a.map (isotopySlice H 1)) β ∧
      (a.map (isotopySlice H 1)).interior ∩ β.interior = ⋃ i ∈ s, ({newPoint i} : Set Space) := by
  obtain ⟨H, _, he⟩ := realize_disjoint_replacements hS hA R hd s
  have hf : ∀ i ∈ s, (((R i).targetCarrier \ marks) ∩ β.interior).Finite := by
    intro i hi
    rw [hpoint i hi]
    exact Set.finite_singleton _
  have hc : ∀ i ∈ s, ∀ x ∈ ((R i).targetCarrier \ marks) ∩ β.interior,
      ∃ C : CarrierCrossingChart (R i).targetCarrier β.1 x,
        Set.range C.map ⊆ interior (R i).disk := by
    intro i hi x hx
    rw [hpoint i hi] at hx
    have he : x = newPoint i := Set.mem_singleton_iff.mp hx
    subst x
    exact hcharts i hi
  refine ⟨H, final_finiteCrossings R s hd he hguard hf hc, ?_⟩
  rw [final_crossings R s he hguard]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hpoint i hi ▸ hx⟩⟩
  · intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, (hpoint i hi).symm ▸ hx⟩⟩

/-- Retained-point windows contribute one crossing; the cut window may
contribute none. Keeping these cases separate is necessary for strict descent. -/
theorem controlled_windows_with_zero_targets
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (R : ι → PatchReplacement a) (s active : Finset ι) (ha : active ⊆ s)
    (hd : Pairwise (fun i j ↦ Disjoint (R i).disk (R j).disk))
    (hguard : Disjoint (a.interior \ patchUnion R s) β.interior)
    (newPoint : ι → Space)
    (hpoint : ∀ i ∈ s, ((R i).targetCarrier \ marks) ∩ β.interior =
      if i ∈ active then {newPoint i} else ∅)
    (hcharts : ∀ i ∈ active, ∃ C : CarrierCrossingChart (R i).targetCarrier β.1 (newPoint i),
      Set.range C.map ⊆ interior (R i).disk) :
    ∃ H : AmbientIsotopy marks,
      FiniteCrossings (a.map (isotopySlice H 1)) β ∧
      (a.map (isotopySlice H 1)).interior ∩ β.interior =
        ⋃ i ∈ active, ({newPoint i} : Set Space) := by
  obtain ⟨H, _, he⟩ := realize_disjoint_replacements hS hA R hd s
  have hf : ∀ i ∈ s, (((R i).targetCarrier \ marks) ∩ β.interior).Finite := by
    intro i hi
    rw [hpoint i hi]
    split_ifs
    · exact Set.finite_singleton _
    · exact Set.finite_empty
  have hc : ∀ i ∈ s, ∀ x ∈ ((R i).targetCarrier \ marks) ∩ β.interior,
      ∃ C : CarrierCrossingChart (R i).targetCarrier β.1 x,
        Set.range C.map ⊆ interior (R i).disk := by
    intro i hi x hx
    rw [hpoint i hi] at hx
    by_cases hiA : i ∈ active
    · rw [ite_eq_left hiA] at hx
      have hx' : x = newPoint i := Set.mem_singleton_iff.mp hx
      subst x
      exact hcharts i hiA
    · simp only [ite_eq_right hiA, Set.mem_empty_iff_false] at hx
  refine ⟨H, final_finiteCrossings R s hd he hguard hf hc, ?_⟩
  rw [final_crossings R s he hguard]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hi, hx⟩ := Set.mem_iUnion.mp hx
    rw [hpoint i hi] at hx
    by_cases hiA : i ∈ active
    · rw [ite_eq_left hiA] at hx
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiA, hx⟩⟩
    · simp only [ite_eq_right hiA, Set.mem_empty_iff_false] at hx
  · intro x hx
    obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hiA, hx⟩ := Set.mem_iUnion.mp hx
    have hxi : x ∈ ((R i).targetCarrier \ marks) ∩ β.interior := by
      rw [hpoint i (ha hiA), ite_eq_left hiA]
      exact hx
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨ha hiA, hxi⟩⟩

end Topo.MarkedSphere.HatcherSurgery.Connection
