import Topo.DiskConeBridge
import Mathlib.Tactic

/-!
# Concrete PL base trees in the Euclidean disc

Boundary leaves are (-1,0),(1,0), interior marks are (-1/4,0),(1/4,0).
The core is horizontal. Each spoke goes through (0,1/2). The spoke is an
injective PL path and its interior is in the open upper half-disc, so it misses
the core interior. Homeomorphism transport preserves this statement.
Smoothing and construction of the full-twist homeomorphism are not done here.
-/

noncomputable section

namespace Topo.DiskArc.Geometry

abbrev Point := ℝ × ℝ

def boundaryX (x : Bool) : ℝ := if x then 1 else -1
def interiorX (i : Bool) : ℝ := if i then 1 / 4 else -(1 / 4)

def spokePoint (x i : Bool) (t : ℝ) : Point :=
  if t ≤ 1 / 2 then (boundaryX x * (1 - 2 * t), t)
  else (interiorX i * (2 * t - 1), 1 - t)

def corePoint (t : ℝ) : Point := (-(1 / 4) + t / 2, 0)

def baseSpoke (x i : Bool) (t : unitInterval) : Point := spokePoint x i t
def baseCore (t : unitInterval) : Point := corePoint t

theorem continuous_spokePoint (x i : Bool) : Continuous (spokePoint x i) := by
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro t ht
  change t = 1 / 2 at ht
  subst t
  norm_num

theorem continuous_baseSpoke (x i : Bool) : Continuous (baseSpoke x i) :=
  (continuous_spokePoint x i).comp continuous_subtype_val

theorem continuous_baseCore : Continuous baseCore := by
  unfold baseCore corePoint
  fun_prop

theorem spokePoint_injective (x i : Bool) : Function.Injective (spokePoint x i) := by
  intro t s he
  cases x <;> cases i <;>
    dsimp [spokePoint, boundaryX, interiorX] at he <;>
    split_ifs at he <;>
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj he <;> nlinarith

theorem baseSpoke_injective (x i : Bool) : Function.Injective (baseSpoke x i) := by
  intro t s he
  exact Subtype.ext (spokePoint_injective x i he)

theorem baseCore_injective : Function.Injective baseCore := by
  intro t s he
  apply Subtype.ext
  have h := congrArg Prod.fst he
  dsimp [baseCore, corePoint] at h
  linarith

theorem baseSpoke_embedding (x i : Bool) : Topology.IsClosedEmbedding (baseSpoke x i) :=
  (continuous_baseSpoke x i).isClosedEmbedding (baseSpoke_injective x i)

theorem baseCore_embedding : Topology.IsClosedEmbedding baseCore :=
  continuous_baseCore.isClosedEmbedding baseCore_injective

@[simp] theorem baseSpoke_zero (x i : Bool) : baseSpoke x i 0 = (boundaryX x, 0) := by
  simp [baseSpoke, spokePoint]

@[simp] theorem baseSpoke_one (x i : Bool) : baseSpoke x i 1 = (interiorX i, 0) := by
  simp [baseSpoke, spokePoint]
  norm_num

def spokePath (x i : Bool) : Path (boundaryX x, (0 : ℝ)) (interiorX i, (0 : ℝ)) where
  toFun := baseSpoke x i
  continuous_toFun := continuous_baseSpoke x i
  source' := baseSpoke_zero x i
  target' := baseSpoke_one x i

def corePath : Path (interiorX false, (0 : ℝ)) (interiorX true, (0 : ℝ)) where
  toFun := baseCore
  continuous_toFun := continuous_baseCore
  source' := by norm_num [baseCore, corePoint, interiorX]
  target' := by norm_num [baseCore, corePoint, interiorX]

theorem spoke_interior_upper (x i : Bool) {t : unitInterval}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) : 0 < (baseSpoke x i t).2 := by
  dsimp [baseSpoke, spokePoint]
  split_ifs <;> dsimp <;> linarith

/-- A geometric disjointness proof, before introducing any arc-class quotient. -/
theorem core_spoke_disjoint (x i : Bool) (s t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) : baseCore s ≠ baseSpoke x i t := by
  intro he
  have hp := spoke_interior_upper x i ht0 ht1
  have hy := congrArg Prod.snd he
  change 0 = (baseSpoke x i t).2 at hy
  linarith

theorem core_in_open_disc (t : unitInterval) :
    (baseCore t).1 ^ 2 + (baseCore t).2 ^ 2 < 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  dsimp [baseCore, corePoint]
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]

theorem spoke_in_open_disc (x i : Bool) {t : unitInterval} (ht0 : 0 < (t : ℝ)) :
    (baseSpoke x i t).1 ^ 2 + (baseSpoke x i t).2 ^ 2 < 1 := by
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have ht0' : 0 ≤ (t : ℝ) := t.2.1
  cases x <;> cases i <;>
    dsimp [baseSpoke, spokePoint, boundaryX, interiorX] <;>
    split_ifs with h <;> dsimp
  all_goals first
    | nlinarith [mul_nonneg ht0' (sub_nonneg.mpr h)]
    | nlinarith [mul_nonneg (sub_nonneg.mpr ht1)
        (show 0 ≤ (t : ℝ) - 1 / 2 by linarith)]

/-- Any common injective coordinate change preserves the base-tree witness. -/
theorem transported_disjoint {Y : Type*} (f : Point → Y) (hf : Function.Injective f)
    (x i : Bool) (s t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    f (baseCore s) ≠ f (baseSpoke x i t) :=
  fun he ↦ core_spoke_disjoint x i s t ht0 ht1 (hf he)

end Topo.DiskArc.Geometry
