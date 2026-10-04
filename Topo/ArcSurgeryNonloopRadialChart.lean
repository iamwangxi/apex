import Topo.ArcSurgeryNonloopRadial

/-! A continuous radial graph has an exhibited transverse square wherever
the other curve is locally an actual radial fiber. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

def centeredParameter (s : unitInterval) (r : ℝ)
    (hlo : 0 ≤ (s : ℝ) - r) (hhi : (s : ℝ) + r ≤ 1) (hr : 0 ≤ r) :
    C(unitInterval, unitInterval) :=
  ⟨affI ⟨(s : ℝ) - r, hlo, by linarith [s.2.2]⟩
    ⟨(s : ℝ) + r, by linarith [s.2.1], hhi⟩, affI_continuous _ _⟩

theorem centeredParameter_val (s : unitInterval) (r : ℝ)
    (hlo : 0 ≤ (s : ℝ) - r) (hhi : (s : ℝ) + r ≤ 1) (hr : 0 ≤ r)
    (u : unitInterval) :
    (centeredParameter s r hlo hhi hr u : ℝ) = (s : ℝ) + r * (2 * (u : ℝ) - 1) := by
  change (1 - (u : ℝ)) * ((s : ℝ) - r) + (u : ℝ) * ((s : ℝ) + r) = _
  ring

theorem centeredParameter_mid (s : unitInterval) (r : ℝ)
    (hlo : 0 ≤ (s : ℝ) - r) (hhi : (s : ℝ) + r ≤ 1) (hr : 0 ≤ r) :
    centeredParameter s r hlo hhi hr mid = s := by
  apply Subtype.ext
  rw [centeredParameter_val]
  norm_num [mid]

theorem centeredParameter_injective (s : unitInterval) (r : ℝ)
    (hlo : 0 ≤ (s : ℝ) - r) (hhi : (s : ℝ) + r ≤ 1) (hr : 0 < r) :
    Function.Injective (centeredParameter s r hlo hhi hr.le) := by
  intro u v he
  have h := congrArg (fun t : unitInterval ↦ (t : ℝ)) he
  rw [centeredParameter_val, centeredParameter_val] at h
  apply Subtype.ext
  nlinarith

theorem centeredParameter_dist (s : unitInterval) (r : ℝ)
    (hlo : 0 ≤ (s : ℝ) - r) (hhi : (s : ℝ) + r ≤ 1) (hr : 0 ≤ r)
    (u : unitInterval) : dist (centeredParameter s r hlo hhi hr u) s ≤ r := by
  rw [Subtype.dist_eq, Real.dist_eq, centeredParameter_val]
  apply abs_le.mpr
  constructor <;> nlinarith [u.2.1, u.2.2]

theorem exists_radial_graph_crossing_chart {E : Set Space} (P : DiskPatch E)
    (η : C(unitInterval, Circle)) (hη : Function.Injective η)
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2)
    (hδpos : ∀ s, s ≠ 0 → s ≠ 1 → 0 < δ s)
    (source β : Arc)
    (hsource : source.1 = Set.range
      (radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num))))
    (s₀ : unitInterval) (hs0 : 0 < s₀) (hs1 : s₀ < 1)
    {O : Set Space} (hO : IsOpen O)
    (hxO : radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num)) s₀ ∈ O)
    (hOm : Disjoint O marks)
    (hlocal : β.1 ∩ O = Set.range (radialFiber P (η s₀)) ∩ O) :
    ∃ C : Connection.CarrierCrossingChart source.1 β.1
      (radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num)) s₀),
      Set.range C.map ⊆ O := by
  let G := radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num))
  let F := radialShell P η δ hδ0 hδh
  have hcenter : F (s₀, mid) = G s₀ := radialShell_mid P η δ hδ0 hδh s₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (hO.preimage F.continuous)
    (s₀, mid) (by change F (s₀, mid) ∈ O; rw [hcenter]; exact hxO)
  let r : ℝ := min (ρ / 2) (min ((s₀ : ℝ) / 2)
    (min ((1 - (s₀ : ℝ)) / 2) (1 / 4)))
  have hs0' : 0 < (s₀ : ℝ) := hs0
  have hs1' : (s₀ : ℝ) < 1 := hs1
  have hr : 0 < r := lt_min (by linarith)
    (lt_min (by linarith) (lt_min (by linarith) (by norm_num)))
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hrs0 : r ≤ (s₀ : ℝ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrs1 : r ≤ (1 - (s₀ : ℝ)) / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hrq : r ≤ 1 / 4 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hlo : 0 ≤ (s₀ : ℝ) - r := by linarith
  have hhi : (s₀ : ℝ) + r ≤ 1 := by linarith
  have hmlo : 0 ≤ (mid : ℝ) - r := by norm_num [mid]; linarith
  have hmhi : (mid : ℝ) + r ≤ 1 := by norm_num [mid]; linarith
  let L := centeredParameter s₀ r hlo hhi hr.le
  let V := centeredParameter mid r hmlo hmhi hr.le
  have hLmid : L mid = s₀ := centeredParameter_mid _ _ _ _ _
  have hVmid : V mid = mid := centeredParameter_mid _ _ _ _ _
  have hLi : Function.Injective L := centeredParameter_injective _ _ _ _ hr
  have hVi : Function.Injective V := centeredParameter_injective _ _ _ _ hr
  have hLpos : ∀ u, 0 < (L u : ℝ) ∧ (L u : ℝ) < 1 := by
    intro u
    have hd := centeredParameter_dist s₀ r hlo hhi hr.le u
    rw [Subtype.dist_eq, Real.dist_eq] at hd
    have hb := abs_le.mp hd
    constructor <;> linarith
  have hδL : ∀ u, 0 < δ (L u) := by
    intro u
    exact hδpos (L u) (fun he ↦ by
      have hh := (hLpos u).1; rw [he] at hh; norm_num at hh)
      (fun he ↦ by have hh := (hLpos u).2; rw [he] at hh; norm_num at hh)
  let c : Rectangle → Space := fun u ↦ F (L u.1, V u.2)
  have hcc : Continuous c := F.continuous.comp
    ((L.continuous.comp continuous_fst).prodMk (V.continuous.comp continuous_snd))
  have hcO : Set.range c ⊆ O := by
    rintro x ⟨u, rfl⟩
    apply hball
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq]
    apply lt_of_le_of_lt (max_le
      (centeredParameter_dist s₀ r hlo hhi hr.le u.1)
      (centeredParameter_dist mid r hmlo hmhi hr.le u.2)) hrρ
  have hci : Function.Injective c := by
    intro u v he
    have he' := (DiskArc.Patch.patchCoordinates P).injective he
    have hangle := radialPoint_direction
      (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).1
      (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).2
      (shellDepth_bounds δ hδ0 hδh (L v.1, V v.2)).1
      (shellDepth_bounds δ hδ0 hδh (L v.1, V v.2)).2 he'
    have h1 : u.1 = v.1 := hLi (hη hangle)
    have hn := congrArg (fun z : GenusTwo.Disk ↦ ‖z.1‖) he'
    change ‖(radialPoint (η (L u.1)) (shellDepth δ (L u.1, V u.2))
      (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).1
      (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).2).1‖ =
      ‖(radialPoint (η (L v.1)) (shellDepth δ (L v.1, V v.2))
      (shellDepth_bounds δ hδ0 hδh (L v.1, V v.2)).1
      (shellDepth_bounds δ hδ0 hδh (L v.1, V v.2)).2).1‖ at hn
    rw [radialPoint_norm, radialPoint_norm] at hn
    change 1 - δ (L u.1) * (1 + ((V u.2 : ℝ) - 1 / 2)) =
      1 - δ (L v.1) * (1 + ((V v.2 : ℝ) - 1 / 2)) at hn
    rw [h1] at hn
    have h2 : V u.2 = V v.2 := Subtype.ext (by nlinarith [hδL v.1])
    exact Prod.ext h1 (hVi h2)
  have hhor : source.1 ∩ Set.range c = Set.range (fun u ↦ c (u, mid)) := by
    rw [hsource]
    apply Set.Subset.antisymm
    · rintro x ⟨⟨s, hs⟩, u, hu⟩
      have he := (DiskArc.Patch.patchCoordinates P).injective (hs.trans hu.symm)
      have ha := radialPoint_direction (hδ0 s) ((hδh s).trans_lt (by norm_num))
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).1
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).2 he
      have hsL : s = L u.1 := hη ha
      have hn := congrArg (fun z : GenusTwo.Disk ↦ ‖z.1‖) he
      change ‖(radialPoint (η s) (δ s) (hδ0 s)
        ((hδh s).trans_lt (by norm_num))).1‖ =
        ‖(radialPoint (η (L u.1)) (shellDepth δ (L u.1, V u.2))
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).1
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).2).1‖ at hn
      rw [radialPoint_norm, radialPoint_norm] at hn
      change 1 - δ s = 1 - δ (L u.1) * (1 + ((V u.2 : ℝ) - 1 / 2)) at hn
      rw [hsL] at hn
      have hv : V u.2 = mid := Subtype.ext (by
        change (V u.2 : ℝ) = 1 / 2
        nlinarith [hδL u.1])
      have hu2 : u.2 = mid := hVi (hv.trans hVmid.symm)
      exact ⟨u.1, by rw [← hu]; cases u; simp_all⟩
    · rintro x ⟨u, rfl⟩
      refine ⟨⟨L u, ?_⟩, ⟨(u, mid), rfl⟩⟩
      change G (L u) = F (L u, V mid)
      rw [hVmid]
      exact (radialShell_mid P η δ hδ0 hδh (L u)).symm
  have hvert : β.1 ∩ Set.range c = Set.range (fun v ↦ c (mid, v)) := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxβ, u, hu⟩
      have hxf : x ∈ Set.range (radialFiber P (η s₀)) :=
        (hlocal ▸ (show x ∈ β.1 ∩ O from ⟨hxβ, hcO ⟨u, hu⟩⟩)).1
      rw [← hu] at hxf
      have ha := (radialPoint_mem_fiber_iff P (η (L u.1)) (η s₀)
        (shellDepth δ (L u.1, V u.2))
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).1
        (shellDepth_bounds δ hδ0 hδh (L u.1, V u.2)).2).mp hxf
      have hu1 : u.1 = mid := hLi ((hη ha).trans hLmid.symm)
      exact ⟨u.2, by rw [← hu]; cases u; simp_all⟩
    · rintro x ⟨v, rfl⟩
      have hxf : c (mid, v) ∈ Set.range (radialFiber P (η s₀)) := by
        apply (radialPoint_mem_fiber_iff P (η (L mid)) (η s₀)
          (shellDepth δ (L mid, V v))
          (shellDepth_bounds δ hδ0 hδh (L mid, V v)).1
          (shellDepth_bounds δ hδ0 hδh (L mid, V v)).2).mpr
        rw [hLmid]
      exact ⟨(hlocal.symm ▸ (show c (mid, v) ∈
        Set.range (radialFiber P (η s₀)) ∩ O from ⟨hxf, hcO (Set.mem_range_self _)⟩)).1,
        Set.mem_range_self _⟩
  have hcmid : c (mid, mid) = G s₀ := by
    change F (L mid, V mid) = _
    rw [hLmid, hVmid]
    exact hcenter
  exact ⟨⟨c, hcc.isClosedEmbedding hci, hcmid, hOm.mono_left hcO, hhor, hvert⟩, hcO⟩

end Topo.MarkedSphere.HatcherSurgery.Nonloop
