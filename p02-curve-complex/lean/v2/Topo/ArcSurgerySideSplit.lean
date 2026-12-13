import Topo.ArcSurgerySideAxisNormal

/-! Frozen independent geometric tasks for the remaining disk-side work.
These propositions are proof obligations, not additional classical inputs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideSplit
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc}

/-- A physical parent along the complete next interval, with its actual
entry side and its local raw boundary at the join. -/
structure ExtensionParent (D : CutData w a) {s c t : unitInterval}
    (B : PositiveBands.Data D s c) where
  disk : Set Space
  patch : DiskPatch disk
  tube : Set Space
  open_tube : IsOpen tube
  source_tube : D.raw.param '' Set.Icc c t ⊆ tube
  source_frontier : D.raw.param '' Set.Icc c t ⊆ frontier disk
  raw_frontier : (D.raw.carrier ∩ disk) ∩ tube ⊆ frontier disk
  old_free : Disjoint a.toArc.interior (interior disk ∩ tube)
  neighborhood : Set Space
  open_neighborhood : IsOpen neighborhood
  foot : D.raw.param c ∈ neighborhood
  boundary_exact : ∀ x ∈ neighborhood, x ∈ frontier disk ↔ x ∈ D.raw.carrier
  normal_entry : ∃ ε : unitInterval, 0 < ε ∧ ∀ u, 0 < u → u < ε →
    RectSeam.fiber B.map 1 u ∈ interior disk ∩ tube

/-- Both complete pieces remain actual bands, and the common seam has the
precise curve and two-dimensional contact fields needed by actual gluing. -/
structure MatchedExtension (D : CutData w a) {s c : unitInterval}
    (_B : PositiveBands.Data D s c) (t : unitInterval) where
  left : PositiveBands.Data D s c
  right : PositiveBands.Data D c t
  matching : Assembly.Matching D left right

/-- A: extend across the whole prescribed parent-boundary interval, rather
than an unspecified smaller positive interval. -/
def WholeIntervalMatching : Prop :=
  ∀ (β : Arc) (w : SegmentWitness β.1) (a : ProperArc) (D : CutData w a),
    D.raw.first ≠ D.raw.last →
    ∀ (s c t : unitInterval), s < c → c < t →
    ∀ (B : PositiveBands.Data D s c),
    ExtensionParent D (t := t) B → Nonempty (MatchedExtension D B t)

/-- B: the initial marked endpoint and crossing are inside one actual
old-free prefix band; the entire remaining interval is the separated back. -/
def InitialCrossingPrefix : Prop :=
  ∀ (β : Arc) (w : SegmentWitness β.1) (a : ProperArc) (D : CutData w a),
    FiniteCrossings a.toArc β → Essential D.raw.carrier → D.raw.first ≠ D.raw.last →
    ∃ c : unitInterval, mid < c ∧ c < 1 ∧
      D.raw.param '' Set.Icc c 1 ⊆ Set.range D.back ∧
      Disjoint (D.raw.param '' Set.Icc c 1) (Set.range D.stem) ∧
      Nonempty (PositiveBands.Data D 0 c)

/-- C: complete the old arc to the boundary of an actual disk, with no
extra boundary branch accumulating at its unmarked interior points. -/
def OldArcBoundary : Prop :=
  ∀ a : ProperArc, ∃ E : Set Space, ∃ _P : DiskPatch E,
    a.carrier ⊆ frontier E ∧
    ∀ x ∈ a.toArc.interior, ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∈ frontier E ↔ y ∈ a.carrier

end Topo.MarkedSphere.ArcSurgerySideSplit
