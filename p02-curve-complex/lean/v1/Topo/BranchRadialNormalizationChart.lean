import Topo.BranchRadialNormalizationPolar
import Topo.IsotopyExtension

/-! A compactly supported polar motion transported into an actual open chart.
The closed disk used for pasting is constructed as a compact image; arbitrary
closures of chart domains are never asserted to be disks. -/
noncomputable section
open Set Topology
namespace Topo.BranchRadialNormalization

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]

abbrev Disk (R : ℝ) := Metric.closedBall (0 : ℂ) R
def diskMap (j : ℂ → X) (R : ℝ) (z : Disk R) : X := j z.1
def carrier (j : ℂ → X) (R : ℝ) : Set X := Set.range (diskMap j R)

theorem carrier_eq (j : ℂ → X) (R : ℝ) :
    carrier j R = j '' Metric.closedBall 0 R := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z.1, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩

theorem carrier_closed {j : ℂ → X} (hj : IsOpenEmbedding j) (R : ℝ) :
    IsClosed (carrier j R) := by
  rw [carrier_eq]
  exact ((isCompact_closedBall (0 : ℂ) R).image hj.continuous).isClosed

def diskChart {j : ℂ → X} (hj : IsOpenEmbedding j) (R : ℝ) :
    Disk R ≃ₜ carrier j R :=
  (hj.isEmbedding.comp IsEmbedding.subtypeVal).toHomeomorph

@[simp] theorem diskChart_apply {j : ℂ → X} (hj : IsOpenEmbedding j)
    (R : ℝ) (z : Disk R) : (diskChart hj R z).1 = j z.1 := rfl

theorem chart_ball_inside {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    {z : ℂ} (hz : ‖z‖ < R) : j z ∈ interior (carrier j R) := by
  have hs : j '' Metric.ball 0 R ⊆ carrier j R := by
    rw [carrier_eq]
    exact Set.image_mono Metric.ball_subset_closedBall
  exact interior_maximal hs (hj.isOpenMap _ Metric.isOpen_ball)
    ⟨z, by simpa using hz, rfl⟩

theorem frontier_radius {j : ℂ → X} (hj : IsOpenEmbedding j) (R : ℝ)
    (z : Disk R) (hz : j z.1 ∈ frontier (carrier j R)) : ‖z.1‖ = R := by
  have hle : ‖z.1‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
  by_contra hn
  have hin := chart_ball_inside hj (lt_of_le_of_ne hle hn)
  exact hz.2 hin

def diskTwist (R : ℝ) (d : ℝ → ℝ) (hd : Continuous d) (s : ℝ) :
    Disk R ≃ₜ Disk R :=
  (twistHomeomorph d hd s).subtype (fun z ↦ by
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact (norm_twist d s z).symm ▸ Iff.rfl)

@[simp] theorem diskTwist_apply (R : ℝ) (d : ℝ → ℝ) (hd : Continuous d)
    (s : ℝ) (z : Disk R) : (diskTwist R d hd s z).1 = twist d s z.1 := rfl

/-- Any continuous radial angle motion vanishing on the outer collar extends
to an ambient motion fixing the prescribed points of the whole space. -/
def chartTwist {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ} (hR : 0 < R)
    (B : Set X) (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (d : ℝ → ℝ) (hd : Continuous d)
    (hout : ∀ r, 2 * R / 3 ≤ r → d r = 0) : AmbientIsotopy B := by
  let e := diskChart hj R
  let L : AmbientIsotopy {x : carrier j R | x.1 ∈ B ∪ frontier (carrier j R)} := {
    slice := fun t ↦ e.symm.trans ((diskTwist R d hd t).trans e)
    continuous := e.continuous.comp
      (((continuous_twist_family hd).comp
        ((continuous_subtype_val.comp (e.symm.continuous.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk
            (fun p ↦ by
              change twist d p.2 (e.symm p.1).1 ∈ Metric.closedBall 0 R
              simpa only [Metric.mem_closedBall, dist_zero_right, norm_twist] using
                (e.symm p.1).2))
    at_zero := fun x ↦ by
      change e (diskTwist R d hd 0 (e.symm x)) = x
      have he : diskTwist R d hd 0 (e.symm x) = e.symm x := by
        apply Subtype.ext; exact twist_zero d _
      rw [he, e.apply_symm_apply]
    fixed := fun t x hx ↦ by
      let z := e.symm x
      have he : j z.1 = x.1 := congrArg Subtype.val (e.apply_symm_apply x)
      have hzle : ‖z.1‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using z.2
      have htw : twist d t z.1 = z.1 := by
        rcases hx with hx | hx
        · have hz0 := hB z.1 hzle (he.symm ▸ hx)
          simp [hz0]
        · have hzR : ‖z.1‖ = R := frontier_radius hj R z (he.symm ▸ hx)
          have houter : 2 * R / 3 ≤ ‖z.1‖ := by rw [hzR]; linarith
          simp [twist, hout _ houter]
      change e (diskTwist R d hd t z) = x
      rw [show diskTwist R d hd t z = z by apply Subtype.ext; exact htw]
      exact e.apply_symm_apply x }
  exact L.extendByIdentity (carrier_closed hj R)

theorem chartTwist_inside {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    (hR : 0 < R) (B : Set X) (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (d : ℝ → ℝ) (hd : Continuous d) (hout : ∀ r, 2 * R / 3 ≤ r → d r = 0)
    (t : unitInterval) {z : ℂ} (hz : ‖z‖ ≤ R) :
    (chartTwist hj hR B hB d hd hout).slice t (j z) = j (twist d t z) := by
  let w : Disk R := ⟨z, by simpa using hz⟩
  change (chartTwist hj hR B hB d hd hout).slice t (diskChart hj R w).1 = _
  unfold chartTwist
  rw [AmbientIsotopy.extendByIdentity_inside]
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, diskChart_apply,
    diskTwist_apply]
  rfl

theorem chartTwist_outside {j : ℂ → X} (hj : IsOpenEmbedding j) {R : ℝ}
    (hR : 0 < R) (B : Set X) (hB : ∀ z, ‖z‖ ≤ R → j z ∈ B → z = 0)
    (d : ℝ → ℝ) (hd : Continuous d) (hout : ∀ r, 2 * R / 3 ≤ r → d r = 0)
    (t : unitInterval) {x : X} (hx : x ∉ carrier j R) :
    (chartTwist hj hR B hB d hd hout).slice t x = x := by
  unfold chartTwist
  exact AmbientIsotopy.extendByIdentity_outside_interior _ _ _
    (fun hi ↦ hx (interior_subset hi))

end Topo.BranchRadialNormalization
