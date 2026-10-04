import Topo.PuncturedDiskClassification

/-!
# The simple-arc homotopy quotient in an actual marked disc

These representatives are actual closed embeddings, with endpoints x=1,
q₁=1/4, with q₂=0 removed and interior in the open disc. Their equivalence
relation is Mathlib path homotopy, not equality of a chosen integer code.
An ambient-isotopy interpretation of spokes still needs the mixed-endpoint
input C4m and coordinate transport. The ordinary core quotient below uses a
filled disk; its interpretation uses corrected C4d ONLY in a disk whose
interior marks are exactly the two core endpoints.
-/

noncomputable section

namespace Topo.DiskArc.Geometry

structure SimpleSpoke where
  path : Path diskBoundaryPoint diskTargetPoint
  embedded : Topology.IsClosedEmbedding (fun t ↦ (path t).1)
  interior : ∀ t : unitInterval, 0 < (t : ℝ) → ‖(path t).1‖ < 1

def standardSimpleSpoke (n : ℤ) : SimpleSpoke where
  path := diskWindingPath n
  embedded := radialSpoke_embedding n
  interior := by
    intro t ht
    change ‖radialSpoke n t‖ < 1
    rw [radialSpoke_norm]
    unfold radialRadius
    linarith

def simpleSpokeSetoid : Setoid SimpleSpoke where
  r a b := a.path.Homotopic b.path
  iseqv := ⟨fun _ ↦ Path.Homotopic.refl _,
    fun h ↦ Path.Homotopic.symm h, fun h₁ h₂ ↦ Path.Homotopic.trans h₁ h₂⟩

abbrev SimpleSpokeClass := Quotient simpleSpokeSetoid

def simpleSpokeCoordinate (a : SimpleSpoke) : ℤ :=
  puncturedDisk_class_equiv.symm (Path.Homotopic.Quotient.mk a.path)

theorem simpleSpokeCoordinate_eq_iff (a b : SimpleSpoke) :
    simpleSpokeCoordinate a = simpleSpokeCoordinate b ↔ a.path.Homotopic b.path := by
  unfold simpleSpokeCoordinate
  rw [puncturedDisk_class_equiv.symm.injective.eq_iff, Path.Homotopic.Quotient.eq]

@[simp] theorem standardSimpleSpoke_coordinate (n : ℤ) :
    simpleSpokeCoordinate (standardSimpleSpoke n) = n :=
  puncturedDisk_class_equiv.symm_apply_apply n

/-- The simple representatives already cover all integers. The normal-form
classification is proved for their actual path-homotopy relation. -/
def simpleSpokeClass_equiv : SimpleSpokeClass ≃ ℤ where
  toFun := Quotient.lift simpleSpokeCoordinate (fun a b h ↦
    (simpleSpokeCoordinate_eq_iff a b).mpr h)
  invFun n := Quotient.mk simpleSpokeSetoid (standardSimpleSpoke n)
  left_inv := by
    intro a
    refine Quotient.inductionOn a ?_
    intro a
    apply Quotient.sound
    apply (simpleSpokeCoordinate_eq_iff _ _).mp
    exact standardSimpleSpoke_coordinate (simpleSpokeCoordinate a)
  right_inv := standardSimpleSpoke_coordinate

/-- The F₁ coordinate of the main model has a genuine geometric interpretation. -/
def simpleSpokeWord_equiv : TwistWord ≃ SimpleSpokeClass :=
  FreeGroup.freeGroupUnitEquivInt.trans simpleSpokeClass_equiv.symm

theorem simpleSpoke_classes_distinct {n m : ℤ} (hnm : n ≠ m) :
    Quotient.mk simpleSpokeSetoid (standardSimpleSpoke n) ≠
      Quotient.mk simpleSpokeSetoid (standardSimpleSpoke m) := by
  intro he
  have hc := congrArg simpleSpokeClass_equiv he
  change simpleSpokeCoordinate (standardSimpleSpoke n) =
    simpleSpokeCoordinate (standardSimpleSpoke m) at hc
  exact hnm (by simpa only [standardSimpleSpoke_coordinate] using hc)

theorem simpleSpoke_classes_infinite : Set.Infinite
    (Set.range (fun n : ℤ ↦ Quotient.mk simpleSpokeSetoid (standardSimpleSpoke n))) := by
  apply Set.infinite_range_of_injective
  intro n m he
  by_contra hnm
  exact simpleSpoke_classes_distinct hnm he

def coreStart : ClosedDisk := ⟨0, by simp⟩
def coreEnd : ClosedDisk := ⟨(1 / 4 : ℂ), by
  norm_num [Metric.mem_closedBall, dist_eq_norm, Complex.norm_def]⟩

structure SimpleCore where
  path : Path coreStart coreEnd
  embedded : Topology.IsClosedEmbedding (fun t ↦ (path t).1)
  interior : ∀ t : unitInterval, ‖(path t).1‖ < 1

theorem radialCore_mem_disk (t : unitInterval) : radialCore t ∈ ClosedDisk := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  simp only [Metric.mem_closedBall, dist_zero_right, radialCore,
    Complex.norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (by positivity)]
  linarith

def coreDiskCurve : C(unitInterval, ClosedDisk) :=
  ⟨fun t ↦ ⟨radialCore t, radialCore_mem_disk t⟩,
    (show Continuous radialCore from by unfold radialCore; fun_prop).subtype_mk
      radialCore_mem_disk⟩

def standardSimpleCore : SimpleCore where
  path := {
    toContinuousMap := coreDiskCurve
    source' := by apply Subtype.ext; simp [coreDiskCurve, radialCore, coreStart]
    target' := by apply Subtype.ext; simp [coreDiskCurve, radialCore, coreEnd] }
  embedded := by
    change Topology.IsClosedEmbedding radialCore
    apply Continuous.isClosedEmbedding
    · unfold radialCore
      fun_prop
    · intro t s he
      apply Subtype.ext
      have hr := congrArg Complex.re he
      change (t : ℝ) / 4 = (s : ℝ) / 4 at hr
      linarith
  interior := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change ‖radialCore t‖ < 1
    simp only [radialCore, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    linarith

def simpleCoreSetoid : Setoid SimpleCore where
  r a b := a.path.Homotopic b.path
  iseqv := ⟨fun _ ↦ Path.Homotopic.refl _,
    fun h ↦ Path.Homotopic.symm h, fun h₁ h₂ ↦ Path.Homotopic.trans h₁ h₂⟩

abbrev SimpleCoreClass := Quotient simpleCoreSetoid

def geometricCore : SimpleCoreClass := Quotient.mk simpleCoreSetoid standardSimpleCore

/-- Genuine uniqueness in the simple-core homotopy quotient. -/
theorem simpleCore_class_unique (a : SimpleCoreClass) : a = geometricCore := by
  refine Quotient.inductionOn a ?_
  intro a
  exact Quotient.sound (closedDisk_paths_homotopic a.path standardSimpleCore.path)

/-- For every actual simple-spoke class choose an embedded representative
disjoint from the same actual core curve. No neighbouring-class premise. -/
theorem simpleSpoke_core_disjoint (a : SimpleSpokeClass) :
    ∃ w : SimpleSpoke, Quotient.mk simpleSpokeSetoid w = a ∧
      ∀ s t : unitInterval, (t : ℝ) < 1 →
        (standardSimpleCore.path s).1 ≠ (w.path t).1 := by
  let n := simpleSpokeClass_equiv a
  refine ⟨standardSimpleSpoke n, simpleSpokeClass_equiv.symm_apply_apply a, ?_⟩
  exact radialCore_spoke_disjoint n

end Topo.DiskArc.Geometry
