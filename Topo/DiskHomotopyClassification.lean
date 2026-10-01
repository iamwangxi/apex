import Topo.DiskWindingGeometry
import Mathlib.Analysis.Convex.Contractible

/-! # Genuine path-homotopy uniqueness in a convex disc -/

noncomputable section

namespace Topo.DiskArc.Geometry

abbrev ClosedDisk := Metric.closedBall (0 : ℂ) 1

instance closedDisk_contractible : ContractibleSpace ClosedDisk :=
  (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩

/-- The ordinary homotopy part of both uniqueness lemmas, for real paths in a disc.
Endpoints are filled in as points. For an ambient-isotopy interpretation, the
core needs C4d with exactly its two endpoints as interior marks; a one-point
spoke needs C4m and a valid marked-disk chart. This is not a homotopy-to-isotopy
bridge for disks with additional interior marks. -/
theorem closedDisk_paths_homotopic {x y : ClosedDisk} (a b : Path x y) : a.Homotopic b :=
  SimplyConnectedSpace.paths_homotopic a b

theorem closedDisk_class_unique (x y : ClosedDisk) :
    ∃! a : Path.Homotopic.Quotient x y, True := by
  refine ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y), trivial, ?_⟩
  intro a _
  exact Subsingleton.elim _ _

/-- Every real path from 1 to 1/4 in the punctured plane is homotopic to one
of the explicitly embedded integer spokes. This completes the torsor model
in the punctured plane, before any homotopy-to-isotopy input. -/
theorem puncturedPlane_path_normalform (p : Path boundaryPoint targetPoint) :
    ∃ n : ℤ, p.Homotopic (windingPath n) := by
  have hp0 : p 0 = expCover 0 := by
    rw [p.source]
    apply Subtype.ext
    simp [boundaryPoint, expCover]
  let Γ := expCover_covering.liftPath p.toContinuousMap 0 hp0
  have hexp : Complex.exp (Γ 1) = (1 / 4 : ℂ) := by
    have he := congr_fun (expCover_covering.liftPath_lifts p.toContinuousMap 0 hp0) 1
    have he' := he.trans p.target
    exact congrArg Subtype.val he'
  have hexp' : Complex.exp (Γ 1) = Complex.exp ((Real.log (1 / 4 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp'
  have hend : logLift n 1 = Γ 1 := by
    rw [hn]
    norm_num [logLift, radialRadius, profile]
    push_cast
    ring
  let pΓ : Path (0 : ℂ) (Γ 1) :=
    ⟨Γ, expCover_covering.liftPath_zero p.toContinuousMap 0 hp0, rfl⟩
  let pLog : Path (0 : ℂ) (Γ 1) := ⟨logLift n, logLift_zero n, hend⟩
  have hl := SimplyConnectedSpace.paths_homotopic pΓ pLog
  change Γ.HomotopicRel (logLift n) {0, 1} at hl
  let e : C(ℂ, PuncturedPlane) := ⟨expCover, expCover_covering.continuous⟩
  have hm := hl.comp_continuousMap e
  have hΓ : e.comp Γ = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact congr_fun (expCover_covering.liftPath_lifts p.toContinuousMap 0 hp0) t
  have hLog : e.comp (logLift n) = (windingPath n).toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact congr_fun (exp_logLift n) t
  rw [hΓ, hLog] at hm
  exact ⟨n, hm⟩

theorem geometric_homotopy_classes_surjective : Function.Surjective
    (fun n : ℤ ↦ Path.Homotopic.Quotient.mk (windingPath n)) := by
  intro a
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := puncturedPlane_path_normalform p
  exact ⟨n, Path.Homotopic.Quotient.eq.mpr hn.symm⟩

/-- A genuine geometric integer classification, not just a word-set bijection. -/
def puncturedPlane_class_equiv : ℤ ≃ Path.Homotopic.Quotient boundaryPoint targetPoint :=
  Equiv.ofBijective (fun n ↦ Path.Homotopic.Quotient.mk (windingPath n))
    ⟨geometric_homotopy_classes_injective, geometric_homotopy_classes_surjective⟩

end Topo.DiskArc.Geometry
