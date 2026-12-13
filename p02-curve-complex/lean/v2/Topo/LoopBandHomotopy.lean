import Topo.LoopBandNormalization

/-! Move band-side based loops to the central band through the rectangle
and vertex disk, preserving the common base point and all other punctures. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon Topo.LoopPaths
variable {E : Type} [Fintype E] {G : ArcSystem E}
  (N : RegularNeighborhood G) [Subsingleton G.Vertex] (v : G.Vertex)

theorem filledBand_embedding (e : E) : IsEmbedding (N.filledBand v e) := by
  apply Topology.IsEmbedding.of_comp (N.filledBand v e).continuous continuous_subtype_val
  exact (N.band_embedding e).isEmbedding

theorem short_side_disk (e : E) (h c : unitInterval) (hh : h = 0 ∨ h = 1) :
    N.filledBand v e (h, c) ∈ Set.range (N.filledDisk v) := by
  apply N.mem_filledDisk v
  have ht : N.tail e = v := Subsingleton.elim _ _
  have hh' : N.head e = v := Subsingleton.elim _ _
  rcases hh with rfl | rfl
  · have hi : N.band e (0, c) ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) := by
      rw [N.attach]
      left
      simp only [ht, ↓reduceIte]
      exact Set.mem_range_self c
    exact hi.2
  · have hi : N.band e (1, c) ∈ Set.range (N.band e) ∩ Set.range (N.vertexDisk v) := by
      rw [N.attach]
      right
      simp only [hh', ↓reduceIte]
      exact Set.mem_range_self c
    exact hi.2

def slicePath (e : E) (b : Bool) (c : unitInterval) :
    Path (N.filledBand v e (orient b 0, c)) (N.filledBand v e (orient b 1, c)) where
  toFun t := N.filledBand v e (orient b t, c)
  continuous_toFun := (N.filledBand v e).continuous.comp
    ((orient_continuous b).prodMk continuous_const)
  source' := rfl
  target' := rfl

theorem slice_endpoint (e : E) (b : Bool) (c h : unitInterval) (hh : h = 0 ∨ h = 1) :
    N.filledBand v e (orient b h, c) ∈ Set.range (N.filledDisk v) := by
  apply N.short_side_disk v e
  rcases hh with rfl | rfl <;> cases b <;> simp [orient]

def sliceLoop (e : E) (b : Bool) (c : unitInterval) : Path (filledBase v.1) (filledBase v.1) :=
  (N.connector v _ (N.slice_endpoint v e b c 0 (Or.inl rfl))).trans
    ((N.slicePath v e b c).trans
      (N.connector v _ (N.slice_endpoint v e b c 1 (Or.inr rfl))).symm)

theorem sliceLoop_center (e : E) (b : Bool) : N.sliceLoop v e b mid = N.centerLoop v e b := rfl

set_option maxHeartbeats 2000000 in
-- The dependent endpoint casts of four band and disk paths need extra elaboration.
theorem sliceLoop_homotopic_center (e : E) (b : Bool) (c : unitInterval) :
    (N.sliceLoop v e b c).Homotopic (N.centerLoop v e b) := by
  let x := N.filledBand v e (orient b 0, c)
  let y := N.filledBand v e (orient b 1, c)
  let x' := N.filledBand v e (orient b 0, mid)
  let y' := N.filledBand v e (orient b 1, mid)
  let C₀ : C(unitInterval, FilledSphere v.1) :=
    ⟨fun s ↦ N.filledBand v e (orient b 0, s),
      (N.filledBand v e).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let C₁ : C(unitInterval, FilledSphere v.1) :=
    ⟨fun s ↦ N.filledBand v e (orient b 1, s),
      (N.filledBand v e).continuous.comp (continuous_const.prodMk continuous_id)⟩
  let V₀ : Path x x' := subPath C₀ c mid
  let V₁ : Path y' y := subPath C₁ mid c
  let R₀ := N.connector v x (N.slice_endpoint v e b c 0 (Or.inl rfl))
  let R₁ := N.connector v y (N.slice_endpoint v e b c 1 (Or.inr rfl))
  let R₀' := N.connector v x' (N.centerPath_endpoint v e b 0 (Or.inl rfl))
  let R₁' := N.connector v y' (N.centerPath_endpoint v e b 1 (Or.inr rfl))
  have hr₀ : ∀ t, R₀ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v x (N.slice_endpoint v e b c 0 (Or.inl rfl))
  have hr₁ : ∀ t, R₁ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v y (N.slice_endpoint v e b c 1 (Or.inr rfl))
  have hr₀' : ∀ t, R₀' t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v x' (N.centerPath_endpoint v e b 0 (Or.inl rfl))
  have hr₁' : ∀ t, R₁' t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v y' (N.centerPath_endpoint v e b 1 (Or.inr rfl))
  have hslice : (N.slicePath v e b c).Homotopic
      (V₀.trans ((N.centerPath v e b).trans V₁)) := by
    let : ContractibleSpace unitInterval :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    apply paths_in_contractible_image (N.filledBand v e) (N.filledBand_embedding v e)
    · exact fun t ↦ Set.mem_range_self _
    · apply trans_mem
      · exact fun t ↦ Set.mem_range_self _
      · apply trans_mem
        · exact fun t ↦ Set.mem_range_self _
        · exact fun t ↦ Set.mem_range_self _
  have hv₀ : ∀ t, V₀ t ∈ Set.range (N.filledDisk v) := by
    intro t
    apply N.short_side_disk v e
    cases b <;> simp [orient]
  have hv₁ : ∀ t, V₁ t ∈ Set.range (N.filledDisk v) := by
    intro t
    apply N.short_side_disk v e
    cases b <;> simp [orient]
  have hleft : (R₀.trans V₀).Homotopic R₀' := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · exact trans_mem R₀ V₀ hr₀ hv₀
    · exact hr₀'
  have hright : (V₁.trans R₁.symm).Homotopic R₁'.symm := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · exact trans_mem V₁ R₁.symm hv₁ (fun t ↦ hr₁ (unitInterval.symm t))
    · exact fun t ↦ hr₁' (unitInterval.symm t)
  open Path.Homotopic.Quotient in
  have hs : Path.Homotopic.Quotient.mk (N.slicePath v e b c) = Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk V₀) (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (N.centerPath v e b)) (Path.Homotopic.Quotient.mk V₁)) :=
    Path.Homotopic.Quotient.eq.mpr hslice
  open Path.Homotopic.Quotient in
  have hl : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk R₀) (Path.Homotopic.Quotient.mk V₀) = Path.Homotopic.Quotient.mk R₀' := Path.Homotopic.Quotient.eq.mpr hleft
  open Path.Homotopic.Quotient in
  have hr : Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk V₁) (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk R₁)) = Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk R₁') := Path.Homotopic.Quotient.eq.mpr hright
  apply Path.Homotopic.Quotient.eq.mp
  open Path.Homotopic.Quotient in
  change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk R₀) (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (N.slicePath v e b c)) (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk R₁))) =
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk R₀') (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (N.centerPath v e b)) (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk R₁')))
  rw [hs]
  calc
    _ = Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk R₀) (Path.Homotopic.Quotient.mk V₀))
        (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (N.centerPath v e b))
          (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk V₁)
            (Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk R₁)))) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by rw [hl, hr]

end Topo.ClassicalInputs.RegularNeighborhood
