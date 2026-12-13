import Topo.ArcSurgerySideCommonWindow

/-! Actual L-shaped disk boundaries force the local disks into their
respective quadrants. Their local intersection is exactly the transverse ray. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.CornerSeam
open ClassicalInputs Topo.PLBigonSurgery

def positiveL (z : GenusTwo.Disk) : Prop :=
  (z.1.im = 0 ∧ 0 ≤ z.1.re) ∨ (z.1.re = 0 ∧ 0 ≤ z.1.im)

def negativeL (z : GenusTwo.Disk) : Prop :=
  (z.1.im = 0 ∧ z.1.re ≤ 0) ∨ (z.1.re = 0 ∧ 0 ≤ z.1.im)

theorem positive_quadrant {E R : Set Space} (P : DiskPatch E)
    (F : C(GenusTwo.Disk, Space)) (hR : ∀ z, z.1.im = 0 → F z ∈ R)
    (hfree : Disjoint R (interior E))
    (hfront : ∀ z, ‖z.1‖ < pmR → (F z ∈ frontier E ↔ positiveL z)) :
    ∀ z : GenusTwo.Disk, ‖z.1‖ < pmR → F z ∈ E → 0 ≤ z.1.re ∧ 0 ≤ z.1.im := by
  let S := F '' pacRegion
  have hpre : IsPreconnected S := pacRegion_isPreconnected.image F F.continuous.continuousOn
  have hnotfront : ∀ z ∈ pacRegion, F z ∉ frontier E := by
    intro z hz hf
    rcases (hfront z hz.1).mp hf with ⟨him, hre⟩ | ⟨hre, him⟩
    · exact hz.2 ⟨hre, by rw [him]⟩
    · exact hz.2 ⟨by rw [hre], him⟩
  have hcover : S ⊆ interior E ∪ Eᶜ := by
    rintro y ⟨z, hz, rfl⟩
    by_cases he : F z ∈ E
    · left
      by_contra hn
      exact hnotfront z hz (P.closed.frontier_eq ▸ ⟨he, hn⟩)
    · exact Or.inr he
  let z : GenusTwo.Disk := dpt ((-(pmR / 4) : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos pmR_pos (by norm_num))]
    linarith [pmR_lt_one])
  have hzn : ‖z.1‖ < pmR := by
    change ‖((-(pmR / 4) : ℝ) : ℂ)‖ < pmR
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (div_pos pmR_pos (by norm_num))]
    linarith [pmR_pos]
  have hzr : z.1.re < 0 := by change -(pmR / 4) < 0; linarith [pmR_pos]
  have hzi : z.1.im = 0 := by simp [z, dpt]
  have hzpac : z ∈ pacRegion := ⟨hzn, fun hp ↦ hzr.not_ge hp.1⟩
  have hzR : F z ∈ R := hR z hzi
  have hout : S ⊆ Eᶜ := by
    have hdis : Disjoint (interior E) Eᶜ :=
      Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
    rcases hpre.subset_or_subset isOpen_interior P.closed.isOpen_compl hdis hcover with hi | ho
    · exact False.elim (Set.disjoint_left.mp hfree hzR (hi ⟨z, hzpac, rfl⟩))
    · exact ho
  intro u hu he
  by_contra hn
  exact hout ⟨u, ⟨hu, hn⟩, rfl⟩ he

theorem negative_quadrant {E R : Set Space} (P : DiskPatch E)
    (F : C(GenusTwo.Disk, Space)) (hR : ∀ z, z.1.im = 0 → F z ∈ R)
    (hfree : Disjoint R (interior E))
    (hfront : ∀ z, ‖z.1‖ < pmR → (F z ∈ frontier E ↔ negativeL z)) :
    ∀ z : GenusTwo.Disk, ‖z.1‖ < pmR → F z ∈ E → z.1.re ≤ 0 ∧ 0 ≤ z.1.im := by
  let ρ := reflDisk (-1) 1 (Or.inr rfl) (Or.inl rfl)
  let G := F.comp ρ
  have hρn : ∀ z, ‖(ρ z).1‖ = ‖z.1‖ := fun z ↦ reflC_norm (Or.inr rfl) (Or.inl rfl) z.1
  have hGR : ∀ z : GenusTwo.Disk, z.1.im = 0 → G z ∈ R := by
    intro z hz
    apply hR (ρ z)
    change (reflC (-1) 1 z.1).im = 0
    simp [reflC_im, hz]
  have hGF : ∀ z : GenusTwo.Disk, ‖z.1‖ < pmR → (G z ∈ frontier E ↔ positiveL z) := by
    intro z hz
    change F (ρ z) ∈ frontier E ↔ _
    rw [hfront (ρ z) (by rw [hρn]; exact hz)]
    simp [negativeL, positiveL, ρ, reflDisk_val, reflC_re, reflC_im]
  intro z hz he
  have h := positive_quadrant P G hGR hfree hGF (ρ z) (by rw [hρn]; exact hz)
    (by change F (ρ (ρ z)) ∈ E; rw [reflDisk_reflDisk]; exact he)
  change 0 ≤ (reflC (-1) 1 z.1).re ∧ 0 ≤ (reflC (-1) 1 z.1).im at h
  simpa [reflC_re, reflC_im] using h

/-- This identifies a two-dimensional disk intersection, rather than just
the intersection of the normal curves. -/
theorem local_intersection {L Q R : Set Space} (PL : DiskPatch L) (PQ : DiskPatch Q)
    (F : C(GenusTwo.Disk, Space)) (hR : ∀ z, z.1.im = 0 → F z ∈ R)
    (hLfree : Disjoint R (interior L)) (hQfree : Disjoint R (interior Q))
    (hLfront : ∀ z, ‖z.1‖ < pmR → (F z ∈ frontier L ↔ negativeL z))
    (hQfront : ∀ z, ‖z.1‖ < pmR → (F z ∈ frontier Q ↔ positiveL z)) :
    (L ∩ Q) ∩ (F '' {z : GenusTwo.Disk | ‖z.1‖ < pmR}) =
      F '' {z : GenusTwo.Disk | ‖z.1‖ < pmR ∧ z.1.re = 0 ∧ 0 ≤ z.1.im} := by
  apply Set.Subset.antisymm
  · rintro y ⟨⟨hyL, hyQ⟩, z, hz, rfl⟩
    have hl := negative_quadrant PL F hR hLfree hLfront z hz hyL
    have hq := positive_quadrant PQ F hR hQfree hQfront z hz hyQ
    exact ⟨z, ⟨hz, le_antisymm hl.1 hq.1, hq.2⟩, rfl⟩
  · rintro y ⟨z, ⟨hz, hre, him⟩, rfl⟩
    exact ⟨⟨PL.closed.frontier_subset ((hLfront z hz).mpr (Or.inr ⟨hre, him⟩)),
      PQ.closed.frontier_subset ((hQfront z hz).mpr (Or.inr ⟨hre, him⟩))⟩, ⟨z, hz, rfl⟩⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.CornerSeam
