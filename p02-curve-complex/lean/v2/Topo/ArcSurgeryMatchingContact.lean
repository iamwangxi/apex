import Topo.ArcSurgeryMatchingScale

/-! Orient the physical raw chart, identify the two complete source bases
near their join, and identify exact transverse normal prefixes. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgerySideTaskMatching.Contact
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery ArcSurgeryTaskSide

theorem orient (e : C(unitInterval, Space)) (hei : Function.Injective e)
    (c : unitInterval) (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = e c)
    (hFR : ∀ z, F z ∈ Set.range e ↔ z.1.im = 0) (b : Bool) :
    ∃ G : C(GenusTwo.Disk, Space), Function.Injective G ∧ G ⟨0, by simp⟩ = e c ∧
      (∀ z, G z ∈ Set.range e ↔ z.1.im = 0) ∧
      (∀ z, z.1.im = 0 → (G z ∈ e '' Set.Icc (0 : unitInterval) c ↔ z.1.re ≤ 0)) ∧
      AxisNormal.curve G true = AxisNormal.curve F b := by
  obtain ⟨σ, hσ, hpref⟩ := Axes.horizontal_prefix_side e hei c hFi hF0 hFR
  have hs : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
  let y : ℝ := if b then 1 else -1
  have hy : y = 1 ∨ y = -1 := by cases b <;> simp [y]
  let R := reflDisk (-σ) y hs hy
  let G := F.comp R
  have hRi : Function.Injective R := reflDisk_injective hs hy
  have hR0 : R ⟨0, by simp⟩ = ⟨0, by simp⟩ := by
    apply Subtype.ext
    simp [R, reflDisk_val, reflC]
  have hGR : ∀ z, G z ∈ Set.range e ↔ z.1.im = 0 := by
    intro z
    change F (R z) ∈ Set.range e ↔ _
    rw [hFR]
    rw [show (R z).1.im = y * z.1.im from reflC_im _ _ _]
    cases b <;> simp [y]
  refine ⟨G, hFi.comp hRi, ?_, hGR, ?_, ?_⟩
  · change F (R ⟨0, by simp⟩) = e c
    rw [hR0, hF0]
  · intro z hz
    have him : (R z).1.im = 0 := by
      rw [show (R z).1.im = y * z.1.im from reflC_im _ _ _, hz, mul_zero]
    change F (R z) ∈ e '' Set.Icc (0 : unitInterval) c ↔ _
    rw [hpref (R z) him]
    rw [show (R z).1.re = (-σ) * z.1.re from reflC_re _ _ _]
    rcases hσ with rfl | rfl <;> constructor <;> intro h <;> nlinarith
  · apply ContinuousMap.ext
    intro u
    change F (R (AxisNormal.disk true u)) = F (AxisNormal.disk b u)
    apply congrArg F
    apply Subtype.ext
    apply Complex.ext <;> cases b <;>
      simp [R, y, AxisNormal.disk, AxisNormal.positiveDisk, reflDisk_val, reflC_re, reflC_im]

theorem parameter_zero (e : C(unitInterval, Space)) (hei : Function.Injective e)
    {c : unitInterval} {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = e c) {z : GenusTwo.Disk} (him : z.1.im = 0)
    {u : unitInterval} (huz : e u = F z) : u = c ↔ z.1.re = 0 := by
  constructor
  · intro he
    subst u
    have hz0 : z = ⟨0, by simp⟩ := hFi (huz.symm.trans hF0.symm)
    exact congrArg (fun q : GenusTwo.Disk ↦ q.1.re) hz0
  · intro hre
    have hz0 : z = ⟨0, by simp⟩ := Subtype.ext (Complex.ext hre him)
    apply hei
    exact huz.trans ((congrArg F hz0).trans hF0)

theorem parameter_le (e : C(unitInterval, Space)) (hei : Function.Injective e)
    {c : unitInterval} {F : C(GenusTwo.Disk, Space)}
    (hpref : ∀ z, z.1.im = 0 → (F z ∈ e '' Set.Icc (0 : unitInterval) c ↔ z.1.re ≤ 0))
    {z : GenusTwo.Disk} (him : z.1.im = 0) {u : unitInterval} (huz : e u = F z) :
    u ≤ c ↔ z.1.re ≤ 0 := by
  have hm : F z ∈ e '' Set.Icc (0 : unitInterval) c ↔ u ≤ c := by
    constructor
    · rintro ⟨v, hv, hvz⟩
      have he : v = u := hei (hvz.trans huz.symm)
      exact he ▸ hv.2
    · intro hu
      exact ⟨u, ⟨u.2.1, hu⟩, huz⟩
  exact hm.symm.trans (hpref z him)

theorem parameter_ge (e : C(unitInterval, Space)) (hei : Function.Injective e)
    {c : unitInterval} {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = e c)
    (hpref : ∀ z, z.1.im = 0 → (F z ∈ e '' Set.Icc (0 : unitInterval) c ↔ z.1.re ≤ 0))
    {z : GenusTwo.Disk} (him : z.1.im = 0) {u : unitInterval} (huz : e u = F z) :
    c ≤ u ↔ 0 ≤ z.1.re := by
  have hle := parameter_le e hei hpref him huz
  have heq := parameter_zero e hei hFi hF0 him huz
  constructor
  · intro hcu
    by_contra hn
    have hr : z.1.re < 0 := not_le.mp hn
    have huc : u ≤ c := hle.mpr hr.le
    have hzero := heq.mp (le_antisymm huc hcu)
    exact hr.ne hzero
  · intro hr
    by_contra hn
    have huc : u < c := not_le.mp hn
    have hzero : z.1.re = 0 := le_antisymm (hle.mp huc.le) hr
    exact huc.ne (heq.mpr hzero)

theorem base_left (e : C(unitInterval, Space)) (hei : Function.Injective e)
    {s c : unitInterval} {F : C(GenusTwo.Disk, Space)}
    (hFR : ∀ z, F z ∈ Set.range e ↔ z.1.im = 0)
    (hpref : ∀ z, z.1.im = 0 → (F z ∈ e '' Set.Icc (0 : unitInterval) c ↔ z.1.re ≤ 0))
    {z : GenusTwo.Disk} (hfar : F z ∉ e '' Set.Icc (0 : unitInterval) s) :
    F z ∈ e '' Set.Icc s c ↔ z.1.im = 0 ∧ z.1.re ≤ 0 := by
  constructor
  · rintro ⟨u, hu, huz⟩
    have him : z.1.im = 0 := (hFR z).mp ⟨u, huz⟩
    exact ⟨him, (parameter_le e hei hpref him huz).mp hu.2⟩
  · rintro ⟨him, hre⟩
    obtain ⟨u, huz⟩ := (hFR z).mpr him
    have huc := (parameter_le e hei hpref him huz).mpr hre
    have hsu : s ≤ u := by
      by_contra hn
      exact hfar ⟨u, ⟨u.2.1, (not_le.mp hn).le⟩, huz⟩
    exact ⟨u, ⟨hsu, huc⟩, huz⟩

theorem base_right (e : C(unitInterval, Space)) (hei : Function.Injective e)
    {c t : unitInterval} {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = e c)
    (hFR : ∀ z, F z ∈ Set.range e ↔ z.1.im = 0)
    (hpref : ∀ z, z.1.im = 0 → (F z ∈ e '' Set.Icc (0 : unitInterval) c ↔ z.1.re ≤ 0))
    {z : GenusTwo.Disk} (hfar : F z ∉ e '' Set.Icc t 1) :
    F z ∈ e '' Set.Icc c t ↔ z.1.im = 0 ∧ 0 ≤ z.1.re := by
  constructor
  · rintro ⟨u, hu, huz⟩
    have him : z.1.im = 0 := (hFR z).mp ⟨u, huz⟩
    exact ⟨him, (parameter_ge e hei hFi hF0 hpref him huz).mp hu.1⟩
  · rintro ⟨him, hre⟩
    obtain ⟨u, huz⟩ := (hFR z).mpr him
    have hcu := (parameter_ge e hei hFi hF0 hpref him huz).mpr hre
    have hut : u ≤ t := by
      by_contra hn
      exact hfar ⟨u, ⟨(not_le.mp hn).le, u.2.2⟩, huz⟩
    exact ⟨u, ⟨hcu, hut⟩, huz⟩

theorem normal_prefix {g f : C(unitInterval, Space)} {d e : unitInterval}
    (hprefix : g '' Set.Icc (0 : unitInterval) d = f '' Set.Icc (0 : unitInterval) e)
    {y : Space} (hfar : y ∉ g '' Set.Icc d 1) :
    y ∈ Set.range g ↔ y ∈ f '' Set.Icc (0 : unitInterval) e := by
  constructor
  · rintro ⟨u, hu⟩
    have hud : u ≤ d := by
      by_contra hn
      exact hfar ⟨u, ⟨(not_le.mp hn).le, u.2.2⟩, hu⟩
    exact hprefix ▸ ⟨u, ⟨u.2.1, hud⟩, hu⟩
  · intro hy
    obtain ⟨u, _, hu⟩ := hprefix.symm ▸ hy
    exact ⟨u, hu⟩

theorem scaled_axis (F : C(GenusTwo.Disk, Space)) (hFi : Function.Injective F)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {e : unitInterval} (hre : r ≤ (e : ℝ))
    (z : GenusTwo.Disk) :
    F (Scale.disk r hr.le hr1 z) ∈ AxisNormal.curve F true '' Set.Icc (0 : unitInterval) e ↔
      z.1.re = 0 ∧ 0 ≤ z.1.im := by
  constructor
  · rintro ⟨u, hu, huz⟩
    have he : AxisNormal.disk true u = Scale.disk r hr.le hr1 z := hFi huz
    have hx := congrArg (fun q : GenusTwo.Disk ↦ q.1.re) he
    have hy := congrArg (fun q : GenusTwo.Disk ↦ q.1.im) he
    have hx' : 0 = r * z.1.re := by simpa [AxisNormal.disk, AxisNormal.positiveDisk] using hx
    have hy' : (u : ℝ) = r * z.1.im := by
      simpa [AxisNormal.disk, AxisNormal.positiveDisk] using hy
    refine ⟨(mul_eq_zero.mp hx'.symm).resolve_left hr.ne', ?_⟩
    nlinarith [u.2.1]
  · rintro ⟨hx, hy⟩
    have hz1 : z.1.im ≤ 1 := (Complex.im_le_norm _).trans (mem_closedBall_zero_iff.mp z.2)
    have hbound : r * z.1.im ≤ (e : ℝ) :=
      (mul_le_of_le_one_right hr.le hz1).trans hre
    let u : unitInterval := ⟨r * z.1.im, mul_nonneg hr.le hy, hbound.trans e.2.2⟩
    refine ⟨u, ⟨u.2.1, hbound⟩, ?_⟩
    change F (AxisNormal.disk true u) = F (Scale.disk r hr.le hr1 z)
    apply congrArg F
    apply Subtype.ext
    apply Complex.ext <;> simp [AxisNormal.disk, AxisNormal.positiveDisk, u, Scale.disk, hx]

end Topo.MarkedSphere.ArcSurgerySideTaskMatching.Contact
