import Topo.ArcSurgeryTaskSide
import Topo.OpenEdgeTwoRays

/-! Explicit straight charts at every unmarked point of one tame arc.
Two unequal unit rays are straightened by an absolute-value shear. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Straight
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

def shear (c : ℝ) (z : ℂ) : ℂ := z + ((c * |z.re| : ℝ) : ℂ) * Complex.I

@[simp] theorem shear_re (c : ℝ) (z : ℂ) : (shear c z).re = z.re := by simp [shear]
@[simp] theorem shear_im (c : ℝ) (z : ℂ) : (shear c z).im = z.im + c * |z.re| := by simp [shear]
@[simp] theorem shear_zero (c : ℝ) : shear c 0 = 0 := by simp [shear]

def shearHomeo (c : ℝ) : ℂ ≃ₜ ℂ where
  toFun := shear c
  invFun := shear (-c)
  left_inv z := by apply Complex.ext <;> simp
  right_inv z := by apply Complex.ext <;> simp
  continuous_toFun := by unfold shear; fun_prop
  continuous_invFun := by unfold shear; fun_prop

def scaleHomeo (p : ℂ) (hp : p ≠ 0) : ℂ ≃ₜ ℂ where
  toFun z := p * z
  invFun z := z / p
  left_inv z := by
    change p * z / p = z
    field_simp
  right_inv z := mul_div_cancel₀ z hp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_id.div_const p

def coefficient (u v : ℂ) : ℂ := (u + v) / (u - v)
def halfDifference (u v : ℂ) : ℂ := (u - v) / 2
def bend (u v z : ℂ) : ℂ := halfDifference u v * shear (coefficient u v).im z

theorem halfDifference_ne {u v : ℂ} (hne : u ≠ v) : halfDifference u v ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)

def bendHomeo (u v : ℂ) (hne : u ≠ v) : ℂ ≃ₜ ℂ :=
  (shearHomeo (coefficient u v).im).trans (scaleHomeo (halfDifference u v) (halfDifference_ne hne))

theorem bend_injective {u v : ℂ} (hne : u ≠ v) : Function.Injective (bend u v) :=
  (bendHomeo u v hne).injective

theorem bend_continuous (u v : ℂ) : Continuous (bend u v) :=
  continuous_const.mul (shearHomeo (coefficient u v).im).continuous

@[simp] theorem bend_zero (u v : ℂ) : bend u v 0 = 0 := by simp [bend]

theorem coefficient_re {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (coefficient u v).re = 0 := by
  have hnorm : u.re * u.re + u.im * u.im = v.re * v.re + v.im * v.im := by
    have hu' := Complex.sq_norm u
    have hv' := Complex.sq_norm v
    rw [hu, Complex.normSq_apply] at hu'
    rw [hv, Complex.normSq_apply] at hv'
    linarith
  rw [coefficient, Complex.div_re, ← add_div]
  simp only [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  have hz : (u.re + v.re) * (u.re - v.re) + (u.im + v.im) * (u.im - v.im) = 0 := by
    nlinarith
  rw [hz, zero_div]

theorem coefficient_pure {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    coefficient u v = ((coefficient u v).im : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [coefficient_re hu hv]
  · simp

theorem bend_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    bend u v 1 = u := by
  have hpure := coefficient_pure hu hv
  simp only [bend, shear, Complex.one_re, abs_one, mul_one]
  rw [← hpure]
  unfold halfDifference coefficient
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem bend_neg_one {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) :
    bend u v (-1) = v := by
  have hpure := coefficient_pure hu hv
  simp only [bend, shear, Complex.neg_re, Complex.one_re, abs_neg, abs_one, mul_one]
  rw [← hpure]
  unfold halfDifference coefficient
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem bend_positive {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    {r : ℝ} (hr : 0 ≤ r) : bend u v (r : ℂ) = r • u := by
  calc
    bend u v (r : ℂ) = r • bend u v 1 := by
      simp only [bend, shear, Complex.ofReal_re, abs_of_nonneg hr, Complex.one_re, abs_one]
      simp only [Complex.real_smul]
      push_cast
      ring
    _ = r • u := by rw [bend_one hu hv hne]

theorem bend_negative {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    {r : ℝ} (hr : 0 ≤ r) : bend u v (-(r : ℂ)) = r • v := by
  calc
    bend u v (-(r : ℂ)) = r • bend u v (-1) := by
      simp only [bend, shear, Complex.neg_re, Complex.ofReal_re, abs_neg, abs_of_nonneg hr,
        Complex.one_re, abs_one]
      simp only [Complex.real_smul]
      push_cast
      ring
    _ = r • v := by rw [bend_neg_one hu hv hne]

def bendBound (u v : ℂ) : ℝ := ‖halfDifference u v‖ * (1 + |(coefficient u v).im|)

theorem bendBound_pos {u v : ℂ} (hne : u ≠ v) : 0 < bendBound u v :=
  mul_pos (norm_pos_iff.mpr (halfDifference_ne hne)) (by positivity)

theorem bend_norm_le (u v z : ℂ) : ‖bend u v z‖ ≤ bendBound u v * ‖z‖ := by
  have hs : ‖shear (coefficient u v).im z‖ ≤ (1 + |(coefficient u v).im|) * ‖z‖ := by
    have htriangle := norm_add_le z ((((coefficient u v).im * |z.re| : ℝ) : ℂ) * Complex.I)
    have hterm : ‖((((coefficient u v).im * |z.re| : ℝ) : ℂ) * Complex.I)‖ =
        |(coefficient u v).im| * |z.re| := by simp
    rw [hterm] at htriangle
    change ‖z + _‖ ≤ _
    nlinarith [Complex.abs_re_le_norm z, abs_nonneg (coefficient u v).im]
  rw [bend, norm_mul, bendBound, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

theorem bend_mem_rays {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    {R : ℝ} {z : ℂ} (hz : ‖bend u v z‖ ≤ R) :
    bend u v z ∈ Topo.OpenEdgeFlatness.ray u R ∪ Topo.OpenEdgeFlatness.ray v R ↔ z.im = 0 := by
  constructor
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · have hzz : z = (r : ℂ) := bend_injective hne (he.trans (bend_positive hu hv hne hr.1).symm)
      simp [hzz]
    · have hzz : z = -(r : ℂ) := bend_injective hne (he.trans (bend_negative hu hv hne hr.1).symm)
      simp [hzz]
  · intro him
    have hreal : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
    by_cases hr : 0 ≤ z.re
    · left
      rw [hreal, bend_positive hu hv hne hr] at hz ⊢
      refine ⟨z.re, ⟨hr, ?_⟩, rfl⟩
      simpa [norm_smul, hu, abs_of_nonneg hr] using hz
    · right
      have hr' : 0 ≤ -z.re := neg_nonneg.mpr (not_le.mp hr).le
      have he : z = -((-z.re : ℝ) : ℂ) := by rw [hreal]; simp
      rw [he, bend_negative hu hv hne hr'] at hz ⊢
      refine ⟨-z.re, ⟨hr', ?_⟩, rfl⟩
      simpa only [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg hr'] using hz

/-- Every finite PL arc has an exhibited small straight closed-disk chart. -/
theorem exists_PL_chart (a : Arc) (hPL : OctahedralPL a.1) {x : Space} (hx : x ∈ a.interior)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), Function.Injective F ∧ F ⟨0, by simp⟩ = x ∧
      Set.range F ⊆ O ∧ (∀ z, F z ∈ a.1 ↔ z.1.im = 0) := by
  obtain ⟨P⟩ := Topo.OpenEdgeFlatness.arc_innerParam a hx
  obtain ⟨V, hV, hxV, dirs, hdirs, hdir⟩ := Topo.OpenEdgeFlatness.pl_directions_near a.1 hPL x
  let j := Topo.OpenEdgeFlatness.centralChart x
  have hj := Topo.OpenEdgeFlatness.centralChart_openEmbedding x
  obtain ⟨R, hR, u, v, hu, hv, huv, hgerm⟩ := Topo.OpenEdgeFlatness.two_ray_germ P hj
    (Topo.OpenEdgeFlatness.centralChart_zero x) (hV.inter hO) ⟨hxV, hxO⟩ hdirs
      (fun z hz hm ↦ hdir z hz ⟨hm.1, hm.2.1⟩)
  let ε := R / bendBound u v
  have hC := bendBound_pos huv
  have hε : 0 < ε := div_pos hR hC
  have hCE : bendBound u v * ε = R := mul_div_cancel₀ R hC.ne'
  let F : C(GenusTwo.Disk, Space) :=
    ⟨fun z ↦ j (bend u v ((ε : ℂ) * z.1)),
      hj.continuous.comp ((bend_continuous u v).comp
        (continuous_const.mul continuous_subtype_val))⟩
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hFi : Function.Injective F := by
    intro z w he
    apply Subtype.ext
    exact mul_left_cancel₀ hεc (bend_injective huv (hj.injective he))
  have hnorm : ∀ z : GenusTwo.Disk, ‖bend u v ((ε : ℂ) * z.1)‖ ≤ R := by
    intro z
    have he : ‖(ε : ℂ) * z.1‖ ≤ ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.mp z.2)
    exact (bend_norm_le _ _ _).trans ((mul_le_mul_of_nonneg_left he hC.le).trans_eq hCE)
  refine ⟨F, hFi, ?_, ?_, ?_⟩
  · change j (bend u v ((ε : ℂ) * 0)) = x
    simpa [j] using Topo.OpenEdgeFlatness.centralChart_zero x
  · rintro y ⟨z, rfl⟩
    exact ((hgerm _ (hnorm z)).1).2
  · intro z
    change j (bend u v ((ε : ℂ) * z.1)) ∈ a.1 ↔ _
    rw [(hgerm _ (hnorm z)).2, bend_mem_rays hu hv huv (hnorm z)]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_eq_zero.trans (or_iff_right hε.ne')

/-- C1 is used on one arc only; pull the entire physical chart back. -/
theorem exists_chart (ht : RelativeTameness) (a : Arc) {x : Space} (hx : x ∈ a.interior)
    {O : Set Space} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ F : C(GenusTwo.Disk, Space), Function.Injective F ∧ F ⟨0, by simp⟩ = x ∧
      Set.range F ⊆ O ∧ (∀ z, F z ∈ a.1 ↔ z.1.im = 0) := by
  obtain ⟨H, hPL⟩ := tame_arc ht a
  let h := isotopySlice H 1
  have hx' : h.1 x ∈ (a.map h).interior := by
    rw [← a.map_interior]
    exact ⟨x, hx, rfl⟩
  obtain ⟨G, hGi, hG0, hGO, hGa⟩ := exists_PL_chart (a.map h) hPL hx'
    (h.1.isOpenMap _ hO) ⟨x, hxO, rfl⟩
  let F : C(GenusTwo.Disk, Space) :=
    ⟨fun z ↦ h.1.symm (G z), h.1.symm.continuous.comp G.continuous⟩
  refine ⟨F, h.1.symm.injective.comp hGi, ?_, ?_, ?_⟩
  · change h.1.symm (G ⟨0, by simp⟩) = x
    rw [hG0, Homeomorph.symm_apply_apply]
  · rintro y ⟨z, rfl⟩
    obtain ⟨p, hp, hpg⟩ := hGO (Set.mem_range_self z)
    change h.1.symm (G z) ∈ O
    rw [← hpg, Homeomorph.symm_apply_apply]
    exact hp
  · intro z
    rw [← hGa]
    change h.1.symm (G z) ∈ a.1 ↔ G z ∈ h.1 '' a.1
    constructor
    · intro hz
      exact ⟨h.1.symm (G z), hz, Homeomorph.apply_symm_apply _ _⟩
    · rintro ⟨p, hp, hpg⟩
      rw [← hpg, Homeomorph.symm_apply_apply]
      exact hp

end Topo.MarkedSphere.ArcSurgeryTaskSide.Straight
