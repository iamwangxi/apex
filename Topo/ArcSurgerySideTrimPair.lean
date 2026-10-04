import Topo.ArcSurgerySidePrefixCrop

/-! Actual trimming and gluing of two matched bands. Protected tubes and
small common normal prefixes are chosen, not supplied as global inputs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.TrimPair
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery

variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : CutData w a)

theorem bottom_image {s t : unitInterval} (hst : s < t) (B : PositiveBands.Data D s t) :
    B.map '' RectSeam.bottom = D.raw.param '' Set.Icc s t := by
  apply Set.Subset.antisymm
  · rintro y ⟨p, hp, hpy⟩
    have he : p = (p.1, 0) := Prod.ext rfl (show p.2 = 0 from hp.2)
    have hm : B.map (p.1, 0) = y := (congrArg B.map he).symm.trans hpy
    exact ⟨affI s t p.1, affI_mem_Icc hst.le p.1, (B.base p.1).symm.trans hm⟩
  · rintro y ⟨u, hu, rfl⟩
    obtain ⟨v, hv⟩ := affI_surj hst hu
    exact ⟨(v, 0), ⟨Set.mem_univ _, rfl⟩, by rw [B.base, hv]⟩

theorem interval_union {s c t : unitInterval} (hsc : s ≤ c) (hct : c ≤ t) :
    Set.Icc s c ∪ Set.Icc c t = Set.Icc s t := by
  ext u
  constructor
  · rintro (hu | hu)
    · exact ⟨hu.1, hu.2.trans hct⟩
    · exact ⟨hsc.trans hu.1, hu.2⟩
  · intro hu
    rcases le_total u c with hc | hc
    · exact Or.inl ⟨hu.1, hc⟩
    · exact Or.inr ⟨hc, hu.2⟩

/-- Given two actual matched normals and the verified local disk-side
condition, this supplies revised disks with exact global intersection and
a genuine glued disk covering both complete raw pieces. -/
theorem merge_matched_pair (hJ : JordanSchoenflies) (hne : D.raw.first ≠ D.raw.last)
    {s c t : unitInterval} (hsc : s < c) (hct : c < t)
    (B₁ : PositiveBands.Data D s c) (B₂ : PositiveBands.Data D c t)
    (k : C(unitInterval, Space)) (hk : Function.Injective k)
    (hk0 : k 0 = RectSeam.fiber B₁.map 1 0)
    (hkg : Set.range k ⊆ Set.range (RectSeam.fiber B₁.map 1) ∩
      Set.range (RectSeam.fiber B₂.map 0))
    {N : Set Space} (hN : IsOpen N) (hcN : D.raw.param c ∈ N)
    (hlocal : (Set.range B₁.map ∩ Set.range B₂.map) ∩ N ⊆
      Set.range (RectSeam.fiber B₁.map 1)) :
    ∃ Q₁ : PositiveBands.Data D s c, ∃ Q₂ : PositiveBands.Data D c t,
      ∃ γ : C(unitInterval, Space), ∃ E : Set Space, ∃ _P : DiskPatch E,
        Set.range Q₁.map ⊆ Set.range B₁.map ∧ Set.range Q₂.map ⊆ Set.range B₂.map ∧
        Function.Injective γ ∧ γ 0 = D.raw.param c ∧
        Set.range Q₁.map ∩ Set.range Q₂.map = Set.range γ ∧
        E = Set.range Q₁.map ∪ Set.range Q₂.map ∧
        D.raw.carrier ∩ E = D.raw.param '' Set.Icc s t ∧
        D.raw.param '' Set.Icc s t ⊆ frontier E ∧ Disjoint a.toArc.interior (interior E) := by
  let C₁ := B₁.map '' RectSeam.bottom
  let C₂ := B₂.map '' RectSeam.bottom
  have hC₁ : IsClosed C₁ := by
    rw [show C₁ = D.raw.param '' Set.Icc s c from bottom_image D hsc B₁]
    exact (isCompact_Icc.image D.raw.param.continuous).isClosed
  have hC₂ : IsClosed C₂ := by
    rw [show C₂ = D.raw.param '' Set.Icc c t from bottom_image D hct B₂]
    exact (isCompact_Icc.image D.raw.param.continuous).isClosed
  have hmeetN : C₁ ∩ C₂ ⊆ N := by
    rw [show C₁ = D.raw.param '' Set.Icc s c from bottom_image D hsc B₁,
      show C₂ = D.raw.param '' Set.Icc c t from bottom_image D hct B₂]
    rintro y ⟨⟨u, hu, huy⟩, ⟨v, hv, hvy⟩⟩
    have huv : u = v := (D.raw.segment hne).injective (huy.trans hvy.symm)
    have huc : u = c := le_antisymm hu.2 (hv.1.trans_eq huv.symm)
    have hyc : y = D.raw.param c := huy.symm.trans (congrArg D.raw.param huc)
    rw [hyc]
    exact hcN
  obtain ⟨U₁, U₂, hU₁, hU₂, hCU₁, hCU₂, hUU⟩ := PrefixCrop.protected_tubes hC₁ hC₂ hN hmeetN
  obtain ⟨ε₁, hε₁, hb₁⟩ := Thin.exists_depth_bound B₁.map hU₁ hCU₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Thin.exists_depth_bound B₂.map hU₂ hCU₂
  have hstart : RectSeam.fiber B₁.map 1 0 = RectSeam.fiber B₂.map 0 0 := by
    change B₁.map (1, 0) = B₂.map (0, 0)
    rw [B₁.base, B₂.base, affI_one, affI_zero]
  obtain ⟨γ, d₁, d₂, hγ, hγ0, hd₁, hdε₁, hd₂, hdε₂, hγ₁, hγ₂⟩ :=
    PrefixCrop.short_common_prefix (RectSeam.fiber B₁.map 1) (RectSeam.fiber B₂.map 0) k
      (RectSeam.fiber_injective B₁.injective 1) (RectSeam.fiber_injective B₂.injective 0)
      hk hk0 (hk0.trans hstart) hkg hε₁ hε₂
  let h₁ : C(unitInterval, unitInterval) := ContinuousMap.const _ d₁
  let h₂ : C(unitInterval, unitInterval) := ContinuousMap.const _ d₂
  let Q₁ := Thin.data B₁ h₁ (fun _ ↦ hd₁)
  let Q₂ := Thin.data B₂ h₂ (fun _ ↦ hd₂)
  have hQ₁ : Set.range Q₁.map ⊆ Set.range B₁.map := Thin.chart_range_subset B₁.map h₁
  have hQ₂ : Set.range Q₂.map ⊆ Set.range B₂.map := Thin.chart_range_subset B₂.map h₂
  have hQU₁ : Set.range Q₁.map ⊆ U₁ := Thin.chart_in_tube B₁.map h₁ hb₁ (fun _ ↦ hdε₁.le)
  have hQU₂ : Set.range Q₂.map ⊆ U₂ := Thin.chart_in_tube B₂.map h₂ hb₂ (fun _ ↦ hdε₂.le)
  have hnormal₁ : Set.range (RectSeam.fiber Q₁.map 1) = Set.range γ := by
    change Set.range (RectSeam.fiber (Thin.chart B₁.map h₁) 1) = _
    rw [Thin.chart_normal_range B₁.map h₁ (fun _ ↦ hd₁) 1]
    exact hγ₁.symm
  have hnormal₂ : Set.range (RectSeam.fiber Q₂.map 0) = Set.range γ := by
    change Set.range (RectSeam.fiber (Thin.chart B₂.map h₂) 0) = _
    rw [Thin.chart_normal_range B₂.map h₂ (fun _ ↦ hd₂) 0]
    exact hγ₂.symm
  have hcut : Set.range Q₁.map ∩ Set.range (RectSeam.fiber B₁.map 1) =
      Set.range (RectSeam.fiber Q₁.map 1) := Thin.chart_meets_normal B₁.injective h₁ 1
  have hQQ : Set.range Q₁.map ∩ Set.range Q₂.map = Set.range γ := by
    apply Set.Subset.antisymm
    · rintro y ⟨hy₁, hy₂⟩
      have hyN := hUU ⟨hQU₁ hy₁, hQU₂ hy₂⟩
      have hyNormal := hlocal ⟨⟨hQ₁ hy₁, hQ₂ hy₂⟩, hyN⟩
      exact hnormal₁ ▸ (hcut ▸ ⟨hy₁, hyNormal⟩)
    · intro y hy
      obtain ⟨u, hu⟩ := hnormal₁.symm ▸ hy
      obtain ⟨v, hv⟩ := hnormal₂.symm ▸ hy
      exact ⟨⟨(1, u), hu⟩, ⟨(0, v), hv⟩⟩
  have h01 : (0 : unitInterval) < 1 := by norm_num
  obtain ⟨⟨P₁⟩, hR₁, hA₁⟩ := PositiveBands.Data.disk_side D hJ Q₁
  obtain ⟨⟨P₂⟩, hR₂, hA₂⟩ := PositiveBands.Data.disk_side D hJ Q₂
  have hfront₁ : Set.range γ ⊆ frontier (Set.range Q₁.map) := by
    rw [← hnormal₁]
    have hh := RectSeam.fiber_right_frontier hJ Q₁.map Q₁.injective h01
    rwa [PositiveBands.full_portion] at hh
  have hfront₂ : Set.range γ ⊆ frontier (Set.range Q₂.map) := by
    rw [← hnormal₂]
    have hh := RectSeam.fiber_left_frontier hJ Q₂.map Q₂.injective h01
    rwa [PositiveBands.full_portion] at hh
  have hnormal0 : RectSeam.fiber Q₁.map 1 0 = γ 0 := by
    change Thin.chart B₁.map h₁ (1, 0) = γ 0
    rw [Thin.chart_base]
    exact hγ0.symm
  have hRγ : D.raw.carrier ∩ Set.range γ ⊆ {γ 0, γ 1} := by
    rintro y ⟨hyr, hyγ⟩
    obtain ⟨u, hu⟩ := hnormal₁.symm ▸ hyγ
    by_cases hu0 : u = 0
    · exact Or.inl (hu.symm.trans (hu0 ▸ hnormal0))
    · exact False.elim ((PositiveBands.normal_free D Q₁ 1 hu0).1 (hu ▸ hyr))
  have hAγ : Disjoint a.toArc.interior (Set.range γ \ {γ 0, γ 1}) := by
    apply Set.disjoint_left.mpr
    rintro y hya ⟨hyγ, hn⟩
    obtain ⟨u, hu⟩ := hnormal₁.symm ▸ hyγ
    have hu0 : u ≠ 0 := fun he ↦ hn (Or.inl (hu.symm.trans (he ▸ hnormal0)))
    exact (PositiveBands.normal_free D Q₁ 1 hu0).2 (hu ▸ hya)
  obtain ⟨o, ho, ho0, ho1, hmeet, hfront⟩ := exists_complementary_arc P₂ hγ hfront₂
  obtain ⟨⟨P⟩, hrawfront, hfree⟩ := Seams.glue_sides hJ P₁ P₂ hγ ho ho0.symm ho1.symm
    hmeet hfront hfront₁ hQQ hR₁ hR₂ hRγ hA₁ hA₂ hAγ
  have hraw : D.raw.carrier ∩ (Set.range Q₁.map ∪ Set.range Q₂.map) =
      D.raw.param '' Set.Icc s t := by
    rw [Set.inter_union_distrib_left, Q₁.raw_exact, Q₂.raw_exact, ← Set.image_union,
      interval_union hsc.le hct.le]
  have hγc : γ 0 = D.raw.param c := by
    have hh := B₁.base 1
    rw [affI_one] at hh
    exact hγ0.trans hh
  exact ⟨Q₁, Q₂, γ, Set.range Q₁.map ∪ Set.range Q₂.map, P, hQ₁, hQ₂, hγ, hγc,
    hQQ, rfl, hraw, fun y hy ↦ hrawfront (hraw.symm ▸ hy), hfree⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.TrimPair
