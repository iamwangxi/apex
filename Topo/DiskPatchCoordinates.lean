import Topo.ClassicalInputs
import Topo.DiskSimpleArcClasses

/-! Coordinates on an exhibited Jordan disk. The only additional classical
input used for normalization is C5e (labelled interior point transport).
No good-face existence, arc classification, adjacency or apex is an input. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry

def complexDiscEquiv : ClosedDisk ≃ₜ ClosedDisc where
  toFun z := ⟨Complex.orthonormalBasisOneI.repr z.1, by
    simpa only [ClosedDisk, ClosedDisc, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using z.2⟩
  invFun z := ⟨Complex.orthonormalBasisOneI.repr.symm z.1, by
    simpa only [ClosedDisk, ClosedDisc, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map] using z.2⟩
  left_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply z.1)
  right_inv z := Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply z.1)
  continuous_toFun := (Complex.orthonormalBasisOneI.repr.continuous.comp
    continuous_subtype_val).subtype_mk (fun z ↦ by
      simpa only [ClosedDisk, ClosedDisc, Metric.mem_closedBall, dist_zero_right,
        Function.comp_apply, LinearIsometryEquiv.norm_map] using z.2)
  continuous_invFun := (Complex.orthonormalBasisOneI.repr.symm.continuous.comp
    continuous_subtype_val).subtype_mk (fun z ↦ by
      simpa only [ClosedDisk, ClosedDisc, Metric.mem_closedBall, dist_zero_right,
        Function.comp_apply, LinearIsometryEquiv.norm_map] using z.2)

structure Coordinates (D : Set Space) where
  equiv : ClosedDisk ≃ₜ D
  inside : ∀ z, (equiv z).1 ∈ interior D ↔ ‖z.1‖ < 1
  boundary : ∀ z, (equiv z).1 ∈ frontier D ↔ ‖z.1‖ = 1

variable {D : Set Space}

def Coordinates.map (c : Coordinates D) : C(ClosedDisk, Space) :=
  ⟨fun z ↦ (c.equiv z).1, continuous_subtype_val.comp c.equiv.continuous⟩

theorem Coordinates.injective (c : Coordinates D) : Function.Injective c.map :=
  Subtype.val_injective.comp c.equiv.injective

def patchCoordinates (P : DiskPatch D) : Coordinates D where
  equiv := complexDiscEquiv.trans P.chart
  inside z := by
    constructor
    · intro hz
      rw [← P.inside] at hz
      obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hz
      have he' : w = complexDiscEquiv z := P.chart.injective (Subtype.ext he)
      subst w
      change ‖Complex.orthonormalBasisOneI.repr z.1‖ < 1 at hw
      simpa only [LinearIsometryEquiv.norm_map] using hw
    · intro hz
      rw [← P.inside]
      exact ⟨_, ⟨complexDiscEquiv z, by
        change ‖Complex.orthonormalBasisOneI.repr z.1‖ < 1
        simpa only [LinearIsometryEquiv.norm_map] using hz,
        rfl⟩, rfl⟩
  boundary z := by
    constructor
    · intro hz
      rw [← P.boundary] at hz
      obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hz
      have he' : w = complexDiscEquiv z := P.chart.injective (Subtype.ext he)
      subst w
      change ‖Complex.orthonormalBasisOneI.repr z.1‖ = 1 at hw
      simpa only [LinearIsometryEquiv.norm_map] using hw
    · intro hz
      rw [← P.boundary]
      exact ⟨_, ⟨complexDiscEquiv z, by
        change ‖Complex.orthonormalBasisOneI.repr z.1‖ = 1
        simpa only [LinearIsometryEquiv.norm_map] using hz,
        rfl⟩, rfl⟩

def rotateDisc (u : ℂ) (hu : ‖u‖ = 1) : ClosedDisk ≃ₜ ClosedDisk where
  toFun z := ⟨u * z.1, by
    change dist (u * z.1) 0 ≤ 1
    rw [dist_zero_right]
    rw [norm_mul, hu, one_mul]
    simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  invFun z := ⟨u⁻¹ * z.1, by
    change dist (u⁻¹ * z.1) 0 ≤ 1
    rw [dist_zero_right]
    rw [norm_mul, norm_inv, hu, inv_one, one_mul]
    simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using z.2⟩
  left_inv z := by
    apply Subtype.ext
    simp [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))]
  right_inv z := by
    apply Subtype.ext
    simp [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mp (by rw [hu]; norm_num))]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul continuous_subtype_val

def Coordinates.rotate (c : Coordinates D) (u : ℂ) (hu : ‖u‖ = 1) : Coordinates D where
  equiv := (rotateDisc u hu).trans c.equiv
  inside z := by simpa [rotateDisc, norm_mul, hu] using c.inside (rotateDisc u hu z)
  boundary z := by simpa [rotateDisc, norm_mul, hu] using c.boundary (rotateDisc u hu z)

def Coordinates.postcompose (c : Coordinates D) (h : D ≃ₜ D)
    (hf : ∀ x : D, x.1 ∈ frontier D → h x = x) : Coordinates D where
  equiv := c.equiv.trans h
  boundary z := by
    constructor
    · intro hz
      have he : h (h (c.equiv z)) = h (c.equiv z) := hf _ hz
      have he' := h.injective he
      exact (c.boundary z).mp (he' ▸ hz)
    · intro hz
      have hb := (c.boundary z).mpr hz
      simpa only [Homeomorph.trans_apply, hf _ hb] using hb
  inside z := by
    have hb : (h (c.equiv z)).1 ∈ frontier D ↔ ‖z.1‖ = 1 := by
      constructor
      · intro hz
        have he := h.injective (hf (h (c.equiv z)) hz)
        exact (c.boundary z).mp (he ▸ hz)
      · intro hz
        have hcz := (c.boundary z).mpr hz
        simpa only [hf _ hcz] using hcz
    change (h (c.equiv z)).1 ∈ interior D ↔ ‖z.1‖ < 1
    rw [mem_interior_iff_notMem_frontier (h (c.equiv z)).2, hb]
    have hz : ‖z.1‖ ≤ 1 := by simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using z.2
    exact ⟨fun hne ↦ lt_of_le_of_ne hz hne, fun hlt ↦ hlt.ne⟩

def discOne : ClosedDisk := ⟨1, by simp⟩
def discZero : ClosedDisk := ⟨0, by simp⟩
def discQuarter : ClosedDisk := coreEnd

/-- Normalize a chosen boundary point using a rotation, before moving interior
labels by the boundary-fixed C5e homeomorphism. -/
def Coordinates.atBoundary (c : Coordinates D) (hD : IsClosed D)
    (x : Space) (hx : x ∈ frontier D) :
    Coordinates D :=
  let z := c.equiv.symm ⟨x, hD.closure_eq ▸ frontier_subset_closure hx⟩
  c.rotate z.1 ((c.boundary z).mp (by simpa [z] using hx))

theorem Coordinates.atBoundary_one (c : Coordinates D) (hD : IsClosed D)
    (x : Space) (hx : x ∈ frontier D) :
    (c.atBoundary hD x hx).map discOne = x := by
  simpa [Coordinates.atBoundary, Coordinates.map, Coordinates.rotate,
    rotateDisc, discOne] using congrArg Subtype.val
      (c.equiv.apply_symm_apply ⟨x, hD.closure_eq ▸ frontier_subset_closure hx⟩)

structure OneFrame (D : Set Space) (x q : Mark) extends Coordinates D where
  start : toCoordinates.map discOne = mark x
  center : toCoordinates.map discZero = mark q

structure TwoFrame (D : Set Space) (x p q : Mark) extends Coordinates D where
  start : toCoordinates.map discOne = mark x
  target : toCoordinates.map discQuarter = mark p
  other : toCoordinates.map discZero = mark q

theorem oneFrame_exists (hC5e : DiskPointTransport) (P : DiskPatch D)
    (x q : Mark) (hx : mark x ∈ frontier D) (hq : mark q ∈ interior D) :
    Nonempty (OneFrame D x q) := by
  let c := (patchCoordinates P).atBoundary P.closed (mark x) hx
  let p : Fin 1 → D := fun _ ↦ c.equiv discZero
  let q' : Fin 1 → D := fun _ ↦ ⟨mark q, interior_subset hq⟩
  obtain ⟨h, hf, hp⟩ := hC5e D P 1 p q'
    (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ (c.inside _).mpr (by simp [discZero])) (fun _ ↦ hq)
  refine ⟨⟨c.postcompose h hf, ?_, ?_⟩⟩
  · change (h (c.equiv discOne)).1 = mark x
    rw [hf _ ((c.boundary _).mpr (by simp [discOne]))]
    exact (patchCoordinates P).atBoundary_one P.closed (mark x) hx
  · exact congrArg Subtype.val (hp 0)

theorem twoFrame_exists (hC5e : DiskPointTransport) (P : DiskPatch D)
    (x p q : Mark) (hx : mark x ∈ frontier D)
    (hp : mark p ∈ interior D) (hq : mark q ∈ interior D) (hpq : p ≠ q) :
    Nonempty (TwoFrame D x p q) := by
  let c := (patchCoordinates P).atBoundary P.closed (mark x) hx
  let a : Fin 2 → D := fun i ↦ c.equiv (if i = 0 then discQuarter else discZero)
  let b : Fin 2 → D := fun i ↦ if i = 0 then ⟨mark p, interior_subset hp⟩
    else ⟨mark q, interior_subset hq⟩
  have ha : Function.Injective a := by
    intro i j he
    have he' := congrArg Subtype.val (c.equiv.injective he)
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | norm_num [discQuarter, discZero, coreEnd] at he'
  have hb : Function.Injective b := by
    intro i j he
    have he' := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp [b] at he' ⊢
    · exact False.elim (hpq (mark_injective he'))
    · exact False.elim (hpq (mark_injective he'.symm))
  obtain ⟨h, hf, hh⟩ := hC5e D P 2 a b ha hb
    (fun i ↦ by apply (c.inside _).mpr; fin_cases i <;>
      norm_num [a, discQuarter, discZero, coreEnd, Complex.norm_def])
    (fun i ↦ by fin_cases i <;> simp [b, hp, hq])
  refine ⟨⟨c.postcompose h hf, ?_, ?_, ?_⟩⟩
  · change (h (c.equiv discOne)).1 = mark x
    rw [hf _ ((c.boundary _).mpr (by simp [discOne]))]
    exact (patchCoordinates P).atBoundary_one P.closed (mark x) hx
  · change (h (c.equiv discQuarter)).1 = mark p
    simpa [a, b] using congrArg Subtype.val (hh 0)
  · change (h (c.equiv discZero)).1 = mark q
    simpa [a, b] using congrArg Subtype.val (hh 1)

end Topo.DiskArc.Patch
