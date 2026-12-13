import Topo.ArcSurgeryHalfWindowMotion

/-! Combine the exhibited local normalizations into one actual sphere motion. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition

def diskUnion {ι : Type*} (D : ι → Set Space) (s : Finset ι) : Set Space := ⋃ i ∈ s, D i

theorem mem_diskUnion {ι : Type*} (D : ι → Set Space) (s : Finset ι) (x : Space) :
    x ∈ diskUnion D s ↔ ∃ i ∈ s, x ∈ D i := by
  simp only [diskUnion, Set.mem_iUnion, exists_prop]

theorem supported_slice_mem {D : Set Space} (H : AmbientIsotopy marks)
    (hfix : ∀ t x, x ∉ D → H.slice t x = x) (t : unitInterval) {x : Space} (hx : x ∈ D) :
    H.slice t x ∈ D := by
  by_contra hn
  have he : H.slice t x = x := (H.slice t).injective (hfix t (H.slice t x) hn)
  rw [he] at hn
  exact hn hx

theorem compose_disjoint_isotopies {ι : Type*} (D : ι → Set Space)
    (H : ι → AmbientIsotopy marks) (hfix : ∀ i t x, x ∉ D i → (H i).slice t x = x)
    (hd : Pairwise (fun i j ↦ Disjoint (D i) (D j))) (s : Finset ι) :
    ∃ K : AmbientIsotopy marks,
      (∀ t x, x ∉ diskUnion D s → K.slice t x = x) ∧
      ∀ i ∈ s, ∀ t x, x ∈ D i → K.slice t x = (H i).slice t x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨AmbientIsotopy.refl marks, fun _ _ _ ↦ rfl, ?_⟩
    intro i hi
    exact False.elim (Finset.notMem_empty i hi)
  | @insert i s hi ih =>
    obtain ⟨K0, hsupport, hlocal⟩ := ih
    let K := K0.trans (H i)
    refine ⟨K, ?_, ?_⟩
    · intro t x hx
      have hx0 : x ∉ diskUnion D s := by
        intro hn
        obtain ⟨j, hj, hxj⟩ := (mem_diskUnion D s x).mp hn
        exact hx ((mem_diskUnion D (insert i s) x).mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
      have hxi : x ∉ D i := fun hn ↦ hx ((mem_diskUnion D (insert i s) x).mpr
        ⟨i, Finset.mem_insert_self _ _, hn⟩)
      change (H i).slice t (K0.slice t x) = x
      rw [hsupport t x hx0]
      exact hfix i t x hxi
    · intro j hj t x hx
      change (H i).slice t (K0.slice t x) = (H j).slice t x
      rcases Finset.mem_insert.mp hj with hji | hj
      · subst j
        have hn : x ∉ diskUnion D s := by
          intro hmem
          obtain ⟨j, hj, hxj⟩ := (mem_diskUnion D s x).mp hmem
          have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
          exact Set.disjoint_left.mp (hd hji) hxj hx
        rw [hsupport t x hn]
      · have hji : j ≠ i := fun he ↦ hi (he ▸ hj)
        rw [hlocal j hj t x hx]
        apply hfix i t
        intro hyi
        exact Set.disjoint_left.mp (hd hji) (supported_slice_mem (H j) (hfix j) t hx) hyi

theorem DisjointFiberWindows.normalization {E : Set Space} {P : DiskPatch E}
    {β : Arc} {points O : Set Space} (W : DisjointFiberWindows P β points O)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) :
    ∃ K : AmbientIsotopy marks, ∃ τ : points → unitInterval,
      (∀ i, 0 < τ i ∧ (τ i = mid ∨ τ i = 1)) ∧
      (∀ t y, y ∉ ⋃ i : points, (W.window i).disk → K.slice t y = y) ∧
      (∀ t y, y ∈ frontier E → K.slice t y = y) ∧
      ∀ i : points, let V := W.window i
        let j := fun z : ClosedDisc ↦ (V.patch.chart z).1
        j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) ⊆
          K.slice 1 '' (j '' Set.range V.fiber.param) ∧
        (K.slice 1 '' (j '' Set.range V.fiber.param)) ∩ (β.1 ∩ V.disk) =
          j '' (V.beta.param '' Set.Icc (0 : unitInterval) (τ i)) := by
  classical
  letI : Fintype points := W.finite.fintype
  have hn := fun i : points ↦ (W.window i).normalization hS hA
  choose H τ hpos hcases hout hboundary hraw hprefix hmeet using hn
  let D := fun i : points ↦ (W.window i).disk
  obtain ⟨K, hsupport, hlocal⟩ := compose_disjoint_isotopies D H hout W.disjoint Finset.univ
  refine ⟨K, τ, fun i ↦ ⟨hpos i, hcases i⟩, ?_, ?_, ?_⟩
  · intro t y hy
    apply hsupport t y
    simpa only [diskUnion, Finset.mem_univ, Set.iUnion_true] using hy
  · intro t y hy
    by_cases hym : y ∈ diskUnion D Finset.univ
    · obtain ⟨i, _, hyi⟩ := (mem_diskUnion D Finset.univ y).mp hym
      rw [hlocal i (Finset.mem_univ _) t y hyi]
      exact hraw i t y hy
    · exact hsupport t y hym
  · intro i
    have himage : K.slice 1 '' ((fun z : ClosedDisc ↦ ((W.window i).patch.chart z).1) ''
        Set.range (W.window i).fiber.param) =
        (H i).slice 1 '' ((fun z : ClosedDisc ↦ ((W.window i).patch.chart z).1) ''
          Set.range (W.window i).fiber.param) := by
      apply Set.image_congr
      rintro y ⟨z, _, rfl⟩
      exact hlocal i (Finset.mem_univ _) 1 _ ((W.window i).patch.chart z).2
    dsimp only
    rw [himage]
    exact ⟨hprefix i, hmeet i⟩

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
