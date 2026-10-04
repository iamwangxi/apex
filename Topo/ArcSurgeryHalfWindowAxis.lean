import Topo.ArcSurgeryHalfWindowRetained

/-! A genuine beta chart determines which vertical half is after the cut. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition

def fullAxisDisk : C(unitInterval, GenusTwo.Disk) :=
  ⟨fun s ↦ ⟨((2 * (s : ℝ) - 1 : ℝ) : ℂ) * Complex.I, by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩

@[simp] theorem fullAxisDisk_re (s : unitInterval) : (fullAxisDisk s).1.re = 0 := by
  simp [fullAxisDisk]

@[simp] theorem fullAxisDisk_im (s : unitInterval) : (fullAxisDisk s).1.im = 2 * (s : ℝ) - 1 := by
  simp [fullAxisDisk]

@[simp] theorem fullAxisDisk_mid : fullAxisDisk mid = ⟨0, by simp⟩ := by
  apply Subtype.ext
  simp [fullAxisDisk, mid]

theorem fullAxisDisk_injective : Function.Injective fullAxisDisk := by
  intro s t he
  have hi := congrArg (fun z : GenusTwo.Disk ↦ z.1.im) he
  rw [fullAxisDisk_im, fullAxisDisk_im] at hi
  exact Subtype.ext (by linarith)

theorem stem_side_in_chart {β : Arc} (w : SegmentWitness β.1) (τ : unitInterval)
    {F : C(GenusTwo.Disk, Space)} (hFi : Function.Injective F)
    (hF0 : F ⟨0, by simp⟩ = w.param τ) (hFb : ∀ z, F z ∈ β.1 ↔ z.1.re = 0) :
    ∃ positive : Bool, ∀ z : GenusTwo.Disk, z.1.re = 0 →
      (F z ∈ w.param '' Set.Icc (0 : unitInterval) τ ↔ height positive z.1 ≤ 0) := by
  let e := F.comp fullAxisDisk
  have hemb : Topology.IsEmbedding w.param :=
    (w.continuous.isClosedEmbedding w.injective).isEmbedding
  have hsub : Set.range e ⊆ Set.range w.param := by
    rintro x ⟨s, rfl⟩
    rw [w.image]
    exact (hFb _).mpr (fullAxisDisk_re s)
  let ρ : Set.range w.param ≃ₜ unitInterval := hemb.toHomeomorph.symm
  let g : unitInterval → unitInterval := fun t ↦ ρ ⟨e t, hsub (Set.mem_range_self t)⟩
  have hgc : Continuous g := ρ.continuous.comp (e.continuous.subtype_mk _)
  have hmap : ∀ t, w.param (g t) = e t := by
    intro t
    exact congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply
      ⟨e t, hsub (Set.mem_range_self t)⟩)
  have hgi : Function.Injective g := by
    intro s t he
    apply (hFi.comp fullAxisDisk_injective)
    exact (hmap s).symm.trans ((congrArg w.param he).trans (hmap t))
  have hmid : g mid = τ := by
    apply w.injective
    have he := hmap mid
    change w.param (g mid) = F (fullAxisDisk mid) at he
    rw [fullAxisDisk_mid, hF0] at he
    exact he
  have haxis : ∀ z : GenusTwo.Disk, z.1.re = 0 →
      ∃ t : unitInterval, e t = F z ∧ (t : ℝ) = (z.1.im + 1) / 2 := by
    intro z hz
    have hb : |z.1.im| ≤ 1 := (Complex.abs_im_le_norm z.1).trans
      (mem_closedBall_zero_iff.mp z.2)
    let t : unitInterval := ⟨(z.1.im + 1) / 2, by
      constructor <;> linarith [(abs_le.mp hb).1, (abs_le.mp hb).2]⟩
    refine ⟨t, ?_, rfl⟩
    apply congrArg F
    apply Subtype.ext
    apply Complex.ext
    · exact (fullAxisDisk_re t).trans hz.symm
    · rw [fullAxisDisk_im]
      change 2 * ((z.1.im + 1) / 2) - 1 = z.1.im
      ring
  have hmem : ∀ z t, e t = F z →
      (F z ∈ w.param '' Set.Icc (0 : unitInterval) τ ↔ g t ≤ τ) := by
    intro z t het
    constructor
    · rintro ⟨u, hu, hux⟩
      have he : u = g t := w.injective (hux.trans ((hmap t).trans het).symm)
      exact he ▸ hu.2
    · intro ht
      exact ⟨g t, ⟨(g t).2.1, ht⟩, (hmap t).trans het⟩
  rcases hgc.strictMono_of_inj hgi with hm | ha
  · refine ⟨true, ?_⟩
    intro z hz
    obtain ⟨t, het, ht⟩ := haxis z hz
    rw [hmem z t het, ← hmid, hm.le_iff_le]
    change (t : ℝ) ≤ 1 / 2 ↔ z.1.im ≤ 0
    rw [ht]
    constructor <;> intro h <;> linarith
  · refine ⟨false, ?_⟩
    intro z hz
    obtain ⟨t, het, ht⟩ := haxis z hz
    have hle : g t ≤ g mid ↔ mid ≤ t := by
      constructor
      · intro h
        by_contra hn
        exact (ha (not_le.mp hn)).not_ge h
      · intro h
        exact ha.antitone h
    rw [hmem z t het, ← hmid, hle]
    change 1 / 2 ≤ (t : ℝ) ↔ -z.1.im ≤ 0
    rw [ht]
    constructor <;> intro h <;> linarith

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
