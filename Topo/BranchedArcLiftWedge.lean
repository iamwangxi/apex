import Topo.BranchedArcLiftLoop

/-! A wedge has a cut point, whereas deleting one point from an embedded
circle leaves a connected set. This proves the loop exclusion literally. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

/-- Punctured circle, proved from its interval quotient parametrization. -/
theorem circle_compl_one_connected : IsConnected ({1}ᶜ : Set Circle) := by
  let e : OpenInterval → Circle := fun t ↦ closeInterval ⟨t, t.2.1.le, t.2.2.le⟩
  have hc : Continuous e := closeInterval_continuous.comp (continuous_subtype_val.subtype_mk _)
  have : ConnectedSpace OpenInterval := isConnected_iff_connectedSpace.mp
    (isConnected_Ioo (show (0 : ℝ) < 1 by norm_num))
  have he : Set.range e = ({1}ᶜ : Set Circle) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      apply closeInterval_ne_one
      · intro h; have hv := congrArg Subtype.val h; exact t.2.1.ne' hv
      · intro h; have hv := congrArg Subtype.val h; exact t.2.2.ne hv
    · intro hz
      obtain ⟨t, ht⟩ := closeInterval_surjective z
      have h0 : t ≠ 0 := by rintro rfl; exact hz (by simpa using ht.symm)
      have h1 : t ≠ 1 := by rintro rfl; exact hz (by simpa using ht.symm)
      have hi : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne t.2.1 (fun h ↦ h0 (Subtype.ext h.symm)),
          lt_of_le_of_ne t.2.2 (fun h ↦ h1 (Subtype.ext h))⟩
      exact ⟨⟨t, hi⟩, ht⟩
  rw [← he]
  exact isConnected_range hc

theorem circle_compl_point_connected (z : Circle) : IsConnected ({z}ᶜ : Set Circle) := by
  have h := (Homeomorph.mulLeft z).isConnected_image.mpr circle_compl_one_connected
  have he : (Homeomorph.mulLeft z) 1 = z := mul_one z
  simpa only [Homeomorph.image_compl, Set.image_singleton, he] using h

/-- Any embedded circle remains connected after one point is removed. -/
theorem embedded_circle_sdiff_point_connected {X : Type*} [TopologicalSpace X]
    {Z : Set X} (a : SurfaceCurves.CircleWitness Z) {w : X} (hw : w ∈ Z) :
    IsConnected (Z \ {w}) := by
  obtain ⟨z, hz⟩ := a.image.ge hw
  have he : a.param '' ({z}ᶜ : Set Circle) = Z \ {w} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨a.image.le ⟨t, rfl⟩, ?_⟩
      intro h
      exact ht (a.embedding.injective ((mem_singleton_iff.mp h).trans hz.symm))
    · rintro ⟨hx, hn⟩
      obtain ⟨t, ht⟩ := a.image.ge hx
      refine ⟨t, ?_, ht⟩
      intro h
      have he : t = z := mem_singleton_iff.mp h
      subst t
      exact hn (mem_singleton_iff.mpr (ht.symm.trans hz))
  rw [← he]
  exact (circle_compl_point_connected z).image _ a.embedding.continuous.continuousOn

/-- The exact singleton intersection gives the wedge joint a cut point. -/
theorem WedgeWitness.joint_cut_point {Z : Set GenusTwo.Space}
    (a : WedgeWitness Z) [T2Space GenusTwo.Space] :
    ¬ IsPreconnected (Z \ {a.joint}) := by
  intro hc
  have hd : (Z \ {a.joint}) ∩ (Set.range a.first ∩ Set.range a.second) = ∅ := by
    rw [a.intersection]
    exact Set.disjoint_iff_inter_eq_empty.mp Set.disjoint_sdiff_left
  have hs : Z \ {a.joint} ⊆ Set.range a.first ∪ Set.range a.second :=
    sdiff_subset.trans a.cover.ge
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc (Set.range a.first)
    (Set.range a.second) (isCompact_range a.first.continuous).isClosed
    (isCompact_range a.second.continuous).isClosed hs hd with h | h
  · have hx : a.second (-1) ∈ Z \ {a.joint} := by
      refine ⟨a.cover.le (Or.inr ⟨-1, rfl⟩), ?_⟩
      intro he
      have hv := a.embedding_second.injective ((mem_singleton_iff.mp he).trans a.based_second.symm)
      have hn : (-1 : Circle) ≠ 1 := by
        intro he; have hh := congrArg (fun z : Circle ↦ (z : ℂ).re) he; norm_num at hh
      exact hn hv
    have hi : a.second (-1) ∈ Set.range a.first ∩ Set.range a.second := ⟨h hx, ⟨-1, rfl⟩⟩
    exact hx.2 (a.intersection.le hi)
  · have hx : a.first (-1) ∈ Z \ {a.joint} := by
      refine ⟨a.cover.le (Or.inl ⟨-1, rfl⟩), ?_⟩
      intro he
      have hv := a.embedding_first.injective ((mem_singleton_iff.mp he).trans a.based_first.symm)
      have hn : (-1 : Circle) ≠ 1 := by
        intro he; have hh := congrArg (fun z : Circle ↦ (z : ℂ).re) he; norm_num at hh
      exact hn hv
    have hi : a.first (-1) ∈ Set.range a.first ∩ Set.range a.second := ⟨⟨-1, rfl⟩, h hx⟩
    exact hx.2 (a.intersection.le hi)

theorem WedgeWitness.not_circle {Z : Set GenusTwo.Space}
    (a : WedgeWitness Z) [T2Space GenusTwo.Space] :
    ¬ Nonempty (SurfaceCurves.CircleWitness Z) := by
  rintro ⟨b⟩
  have hw : a.joint ∈ Z := a.cover.le (Or.inl ⟨1, a.based_first⟩)
  exact a.joint_cut_point (embedded_circle_sdiff_point_connected b hw).isPreconnected

theorem loop_preimage_not_circle (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set MarkedSphere.Space} (a : MarkedSphere.CircleWitness Z) :
    ¬ Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Z)) := by
  have : T2Space GenusTwo.Space := C.regular.1
  obtain ⟨w⟩ := loop_preimage_wedge C hL a
  exact w.not_circle

end Topo.GenusTwoPreimages
