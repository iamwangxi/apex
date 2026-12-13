import Topo.TwoPointMarkedDisks
import Topo.BranchedArcDictionaryTwistSanity

/-! Mark preservation follows from the actual half-twist certificate,
including the full annular quotient model and its support. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere TwistModel TwistClassical

theorem quotientBranch_pair :
    quotientBranch = {q (1, half), q (-1, half)} := by
  simp [quotientBranch, branch]

theorem quotientTwist_branch_image : quotientTwist '' quotientBranch = quotientBranch := by
  rw [quotientBranch_pair]
  simp only [Set.image_pair, quotientTwist_swaps_branches.1, quotientTwist_swaps_branches.2]
  exact Set.pair_comm _ _

theorem quotientTwist_branch_square {x : QuotientDisk} (hx : x ∈ quotientBranch) :
    quotientTwist (quotientTwist x) = x := by
  rw [quotientBranch_pair] at hx
  rcases hx with rfl | hx
  · rw [quotientTwist_swaps_branches.1, quotientTwist_swaps_branches.2]
  · have hx' : x = q (-1, half) := hx
    rw [hx', quotientTwist_swaps_branches.2, quotientTwist_swaps_branches.1]

theorem halfTwist_mark_mem {B Z : Set Space} {f : Space ≃ₜ Space}
    (H : HalfTwist B Z f) {x : Space} (hx : x ∈ B) : f x ∈ B := by
  by_cases hs : x ∈ Set.range H.chart
  · have hm : x ∈ H.chart '' quotientBranch := H.marks_exact ▸ ⟨hs, hx⟩
    obtain ⟨u, hu, rfl⟩ := hm
    rw [H.on_support]
    have ht : quotientTwist u ∈ quotientBranch :=
      quotientTwist_branch_image ▸ ⟨u, hu, rfl⟩
    have hm' : H.chart (quotientTwist u) ∈ Set.range H.chart ∩ B :=
      H.marks_exact.symm ▸ ⟨quotientTwist u, ht, rfl⟩
    exact hm'.2
  · simpa only [H.off_support x hs] using hx

theorem halfTwist_mark_square {B Z : Set Space} {f : Space ≃ₜ Space}
    (H : HalfTwist B Z f) {x : Space} (hx : x ∈ B) : f (f x) = x := by
  by_cases hs : x ∈ Set.range H.chart
  · have hm : x ∈ H.chart '' quotientBranch := H.marks_exact ▸ ⟨hs, hx⟩
    obtain ⟨u, hu, rfl⟩ := hm
    rw [H.on_support, H.on_support, quotientTwist_branch_square hu]
  · rw [H.off_support x hs, H.off_support x hs]

theorem halfTwist_marks_image {B Z : Set Space} {f : Space ≃ₜ Space}
    (H : HalfTwist B Z f) : f '' B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact halfTwist_mark_mem H hy
  · intro hx
    exact ⟨f x, halfTwist_mark_mem H hx, halfTwist_mark_square H hx⟩

def markedHalfTwist {B Z : Set Space} {f : Space ≃ₜ Space} (H : HalfTwist B Z f) :
    MarkedHomeo B := ⟨f, halfTwist_marks_image H⟩

end Topo.TwoPointDiskTwist
