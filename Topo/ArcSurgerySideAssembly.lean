import Topo.ArcSurgerySideReband

/-! Actual matched steps, rebanding, and finite assembly of complete raw
prefixes. The construction records the disks used at every step. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Assembly
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

/-- These are the concrete fields consumed by the existing trimming theorem. -/
structure Matching {s c t : unitInterval}
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t) where
  curve : C(unitInterval, Space)
  injective : Function.Injective curve
  start : curve 0 = RectSeam.fiber B₁.map 1 0
  shared : Set.range curve ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
    Set.range (RectSeam.fiber B₂.map 0)
  window : Set Space
  open_window : IsOpen window
  foot : D.raw.param c ∈ window
  local_intersection : (Set.range B₁.map ∩ Set.range B₂.map) ∩ window ⊆
    Set.range (RectSeam.fiber B₁.map 1)

/-- A verified matched step produces a band on the whole combined interval. -/
theorem advance_matched (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c) (hct : c < t)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (M : Matching D B₁ B₂) : Nonempty (PositiveBands.Data D s t) := by
  obtain ⟨_, _, _, E, P, _, _, _, _, _, _, hraw, hfront, hfree⟩ :=
    TrimPair.merge_matched_pair D hJ hne hsc hct B₁ B₂ M.curve M.injective
      M.start M.shared M.open_window M.foot M.local_intersection
  obtain ⟨B, _⟩ := Reband.of_disk D hne (hsc.trans hct) P hraw hfront hfree
    isOpen_univ (Set.subset_univ _)
  exact ⟨B⟩

def advance (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c) (hct : c < t)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (M : Matching D B₁ B₂) : PositiveBands.Data D s t :=
  Classical.choice (advance_matched D hJ hne hsc hct B₁ B₂ M)

/-- A finite sequence of actual extensions; every node includes its resulting
complete prefix band, rather than a hypothetical supplier of next steps. -/
inductive Construction (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last) :
    (t : unitInterval) → PositiveBands.Data D 0 t → Type
  | start {t : unitInterval} (ht : 0 < t) (B : PositiveBands.Data D 0 t) :
      Construction hJ hne t B
  | append {c t : unitInterval} {B : PositiveBands.Data D 0 c}
      (previous : Construction hJ hne c B) (hc : 0 < c) (hct : c < t)
      (next : PositiveBands.Data D c t) (matched : Matching D B next) :
      Construction hJ hne t (advance D hJ hne hc hct B next matched)

theorem raw_full_image : D.raw.param '' Set.Icc (0 : unitInterval) 1 = D.raw.carrier := by
  apply Set.Subset.antisymm
  · rintro y ⟨u, _, rfl⟩
    exact Set.mem_range_self u
  · rintro y ⟨u, rfl⟩
    exact ⟨u, u.2, rfl⟩

theorem finish_band (hJ : JordanSchoenflies) (B : PositiveBands.Data D 0 1) :
    ∃ E : Set Space, ∃ _P : DiskPatch E,
      D.raw.carrier ⊆ frontier E ∧ Disjoint a.toArc.interior (interior E) := by
  obtain ⟨⟨P⟩, hfront, hfree⟩ := PositiveBands.Data.disk_side D hJ B
  refine ⟨Set.range B.map, P, ?_, hfree⟩
  intro y hy
  have hyE : y ∈ Set.range B.map := by
    have hh : y ∈ D.raw.carrier ∩ Set.range B.map :=
      B.raw_exact.symm ▸ (raw_full_image D).symm ▸ hy
    exact hh.2
  exact hfront ⟨hy, hyE⟩

/-- Finite assembly reaches precisely the frozen conclusion for this Cut. -/
theorem finish (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {B : PositiveBands.Data D 0 1} (_C : Construction D hJ hne 1 B) :
    ∃ E : Set Space, ∃ _P : DiskPatch E,
      D.raw.carrier ⊆ frontier E ∧ Disjoint a.toArc.interior (interior E) :=
  finish_band D hJ B

end Topo.MarkedSphere.ArcSurgeryTaskSide.Assembly
