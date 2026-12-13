import Topo.ArcSurgeryConnectionReplace

/-! A finite family of disjoint, exhibited window replacements is realized
by one actual ambient isotopy. Global simplicity is inherited from that
isotopy, rather than assumed for an unverified concatenation of local pieces. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery
variable {ι : Type} {a : Arc}
local instance : DecidableEq ι := Classical.decEq ι

def patchUnion (R : ι → PatchReplacement a) (s : Finset ι) : Set Space :=
  ⋃ i ∈ s, (R i).disk

def targetUnion (R : ι → PatchReplacement a) (s : Finset ι) : Set Space :=
  ⋃ i ∈ s, (R i).targetCarrier

theorem mem_patchUnion (R : ι → PatchReplacement a) (s : Finset ι) (x : Space) :
    x ∈ patchUnion R s ↔ ∃ i ∈ s, x ∈ (R i).disk := by simp [patchUnion]

theorem mem_targetUnion (R : ι → PatchReplacement a) (s : Finset ι) (x : Space) :
    x ∈ targetUnion R s ↔ ∃ i ∈ s, x ∈ (R i).targetCarrier := by simp [targetUnion]

theorem patchUnion_insert (R : ι → PatchReplacement a) (s : Finset ι) (i : ι) :
    patchUnion R (insert i s) = (R i).disk ∪ patchUnion R s := by
  ext x
  simp only [mem_patchUnion, Finset.mem_insert, Set.mem_union]
  aesop

theorem targetUnion_insert (R : ι → PatchReplacement a) (s : Finset ι) (i : ι) :
    targetUnion R (insert i s) = (R i).targetCarrier ∪ targetUnion R s := by
  ext x
  simp only [mem_targetUnion, Finset.mem_insert, Set.mem_union]
  aesop

theorem targetUnion_subset (R : ι → PatchReplacement a) (s : Finset ι) :
    targetUnion R s ⊆ patchUnion R s := by
  intro x hx
  obtain ⟨i, hi, hx⟩ := (mem_targetUnion R s x).mp hx
  exact (mem_patchUnion R s x).mpr ⟨i, hi, (R i).target_subset hx⟩

theorem patchUnion_closed (R : ι → PatchReplacement a) (s : Finset ι) :
    IsClosed (patchUnion R s) := by
  induction s using Finset.induction_on with
  | empty => simp [patchUnion]
  | @insert i s hi ih => rw [patchUnion_insert]; exact (R i).patch.closed.union ih

theorem agrees_on_disjoint {b : Arc} {D T E : Set Space}
    (he : b.1 = (a.1 \ D) ∪ T) (hTD : T ⊆ D) (hDE : Disjoint D E) :
    b.1 ∩ E = a.1 ∩ E := by
  ext x
  rw [he]
  constructor
  · rintro ⟨⟨hx, _⟩ | hx, hxE⟩
    · exact ⟨hx, hxE⟩
    · exact False.elim (Set.disjoint_left.mp hDE (hTD hx) hxE)
  · rintro ⟨hx, hxE⟩
    exact ⟨Or.inl ⟨hx, fun hxD ↦ Set.disjoint_left.mp hDE hxD hxE⟩, hxE⟩

def PatchReplacement.rebase {b : Arc} (R : PatchReplacement a)
    (he : b.1 ∩ R.disk = a.1 ∩ R.disk) : PatchReplacement b where
  disk := R.disk
  patch := R.patch
  no_marks := R.no_marks
  source := R.source
  target := R.target
  source_exact := R.source_exact.trans he.symm
  same_start := R.same_start
  same_finish := R.same_finish

theorem disjoint_replacement_formula {A D E T U : Set Space}
    (hT : T ⊆ D) (hDE : Disjoint D E) :
    (((A \ D) ∪ T) \ E) ∪ U = (A \ (E ∪ D)) ∪ (U ∪ T) := by
  ext x
  constructor
  · rintro (⟨⟨ha, hnD⟩ | ht, hnE⟩ | hu)
    · exact Or.inl ⟨ha, fun he ↦ he.elim hnE hnD⟩
    · exact Or.inr (Or.inr ht)
    · exact Or.inr (Or.inl hu)
  · rintro (⟨ha, hn⟩ | (hu | ht))
    · exact Or.inl ⟨Or.inl ⟨ha, fun hd ↦ hn (Or.inr hd)⟩,
        fun he ↦ hn (Or.inl he)⟩
    · exact Or.inr hu
    · exact Or.inl ⟨Or.inr ht, fun he ↦ Set.disjoint_left.mp hDE (hT ht) he⟩

theorem realize_disjoint_replacements (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (R : ι → PatchReplacement a)
    (hd : Pairwise (fun i j ↦ Disjoint (R i).disk (R j).disk)) (s : Finset ι) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ patchUnion R s → H.slice t x = x) ∧
      (a.map (isotopySlice H 1)).1 = (a.1 \ patchUnion R s) ∪ targetUnion R s := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨AmbientIsotopy.refl marks, fun _ _ _ ↦ rfl, ?_⟩
    change id '' a.1 = _
    simp [patchUnion, targetUnion]
  | @insert i s hi ih =>
    obtain ⟨H0, hsupport0, hformula0⟩ := ih
    let a0 := a.map (isotopySlice H0 1)
    have hdi : Disjoint (patchUnion R s) (R i).disk := by
      apply Set.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨j, hj, hxJ⟩ := (mem_patchUnion R s x).mp hx
      have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
      exact Set.disjoint_left.mp (hd hji) hxJ hxI
    have hagree : a0.1 ∩ (R i).disk = a.1 ∩ (R i).disk :=
      agrees_on_disjoint hformula0 (targetUnion_subset R s) hdi
    let Ri := (R i).rebase hagree
    obtain ⟨H1, hsupport1, hformula1⟩ := realize_patchReplacement hS hA Ri
    let H := H0.trans H1
    have hmaps : (a.map (isotopySlice H 1)).1 = (a0.map (isotopySlice H1 1)).1 := by
      change (H1.slice 1 ∘ H0.slice 1) '' a.1 = H1.slice 1 '' (H0.slice 1 '' a.1)
      rw [Set.image_image]
      rfl
    refine ⟨H, ?_, ?_⟩
    · intro t x hx
      have hx0 : x ∉ patchUnion R s := fun h ↦ hx
        (by rw [patchUnion_insert]; exact Or.inr h)
      have hx1 : x ∉ (R i).disk := fun h ↦ hx
        (by rw [patchUnion_insert]; exact Or.inl h)
      change H1.slice t (H0.slice t x) = x
      rw [hsupport0 t x hx0]
      exact hsupport1 t x hx1
    · rw [hmaps, hformula1]
      change (a0.1 \ (R i).disk) ∪ (R i).targetCarrier = _
      rw [hformula0, patchUnion_insert, targetUnion_insert]
      exact disjoint_replacement_formula (targetUnion_subset R s) hdi

theorem final_agrees_on_patch {b : Arc} (R : ι → PatchReplacement a) (s : Finset ι)
    (hd : Pairwise (fun i j ↦ Disjoint (R i).disk (R j).disk))
    (he : b.1 = (a.1 \ patchUnion R s) ∪ targetUnion R s) {i : ι} (hi : i ∈ s) :
    b.1 ∩ interior (R i).disk = (R i).targetCarrier ∩ interior (R i).disk := by
  ext x
  rw [he]
  constructor
  · rintro ⟨⟨_, hn⟩ | ht, hx⟩
    · exact False.elim (hn ((mem_patchUnion R s x).mpr ⟨i, hi, interior_subset hx⟩))
    · obtain ⟨j, hj, hxJ⟩ := (mem_targetUnion R s x).mp ht
      by_cases hji : j = i
      · exact ⟨hji ▸ hxJ, hx⟩
      · exact False.elim (Set.disjoint_left.mp (hd hji)
          ((R j).target_subset hxJ) (interior_subset hx))
  · rintro ⟨ht, hx⟩
    exact ⟨Or.inr ((mem_targetUnion R s x).mpr ⟨i, hi, ht⟩), hx⟩

end Topo.MarkedSphere.HatcherSurgery.Connection
