import Topo.PLBigonSurgerySpectatorChooseCharts
import Topo.PLBigonSurgerySpectatorRSideWindow

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

def UnmarkedThinDisk : Prop :=
  ∀ (a b : Arc), FiniteCrossings a b → ∀ W : EmptyBigon a b, W.left 1 ∉ marks →
    ∀ U : Set Space, IsOpen U → W.carrier ⊆ U → Disjoint U marks →
      ∀ T : Set Space, IsOpen T → Set.range W.right ⊆ T →
        Nonempty (ThinBigonDisk a b U T)

theorem unmarkedThinDisk (hJ : JordanSchoenflies) : UnmarkedThinDisk := by
  intro a b hab W hqmCorner U hU hWU hUm T hT hRT
  have hbc : IsClosed b.1 := arc_isClosed b
  have hp : W.left 0 ∈ U ∩ T :=
    ⟨hWU (left_subset_carrier W ⟨0, rfl⟩), hRT ⟨0, W.start.symm⟩⟩
  have hq : W.left 1 ∈ U ∩ T :=
    ⟨hWU (left_subset_carrier W ⟨1, rfl⟩), hRT ⟨1, W.finish.symm⟩⟩
  obtain ⟨Fp, Fq, hFpi, hFp0, hFpO, hFpm, hFpa, hFpb, hFqi, hFq0, hFqO, hFqm, hFqa, hFqb,
    hdisj⟩ := exists_corner_charts hab W hqmCorner (hU.inter hT) hp hq
  obtain ⟨Fp', Fq', E, hCp, hCq, hrp, hrq, ⟨PE⟩, hE, hEint⟩ :=
    exists_bigon_corner_data hJ hab W hFpi hFpa hFpb (Or.inl hFp0) hFqi hFqa hFqb
      (Or.inr hFq0) hdisj
  have hdisj' : Disjoint (Set.range Fp') (Set.range Fq') := by
    rw [hrp, hrq]
    exact hdisj
  have hmp : Disjoint (Set.range Fp') marks := by
    rw [hrp]
    exact hFpm
  have hmq : Disjoint (Set.range Fq') marks := by
    rw [hrq]
    exact hFqm
  obtain ⟨A, w, t0, t1, ht01, hZE, hcl, hf0, hf1, hiso0, hiso1⟩ :=
    exits_of_corner_window hJ hab W W.crossing_corner.1.2 hqmCorner hCp hCq hdisj' hmp hmq hE hEint
  have hEU : E ⊆ U := by
    rw [hE]
    refine Set.union_subset (Set.union_subset hWU ?_) ?_
    · intro x hx
      have h1 := closure_pac_subset_range Fp' hx
      rw [hrp] at h1
      exact (hFpO h1).1
    · intro x hx
      have h1 := closure_pac_subset_range Fq' hx
      rw [hrq] at h1
      exact (hFqO h1).1
  have hRp : Set.range Fp' ⊆ T := by
    rw [hrp]
    exact fun x hx ↦ (hFpO hx).2
  have hRq : Set.range Fq' ⊆ T := by
    rw [hrq]
    exact fun x hx ↦ (hFqO hx).2
  obtain ⟨θ, hθi, hθE, hθ0, hθ1, hθT, hθB, hs0b, hs1b⟩ :=
    rsideArc_for_window hJ hab W hCp hCq hdisj' hE w ht01 hZE hf0 hf1 hRT hRp hRq
  have hO : IsOpen (T ∩ b.1ᶜ) := hT.inter hbc.isOpen_compl
  have hG : IsOpen (T ∩ (closure (b.1 \ E))ᶜ) := hT.inter isClosed_closure.isOpen_compl
  have hθG : Set.range θ ⊆ T ∩ (closure (b.1 \ E))ᶜ := fun x hx ↦
    ⟨hθT hx, fun hcl' ↦ Set.disjoint_left.mp hθB hx hcl'⟩
  have hGO : (T ∩ (closure (b.1 \ E))ᶜ) \ E ⊆ T ∩ b.1ᶜ := by
    rintro x ⟨⟨hxT, hxcl⟩, hxE⟩
    exact ⟨hxT, fun hxb ↦ hxcl (subset_closure ⟨hxb, hxE⟩)⟩
  have hs0O : w.param t0 ∈ T ∩ b.1ᶜ := by
    refine ⟨?_, hs0b⟩
    rw [← hθ0]
    exact hθT ⟨0, rfl⟩
  have hs1O : w.param t1 ∈ T ∩ b.1ᶜ := by
    refine ⟨?_, hs1b⟩
    rw [← hθ1]
    exact hθT ⟨1, rfl⟩
  obtain ⟨D, ⟨PD⟩, hED, hDU, hf0D, hf1D, haD, hintD, β, hβi, hβD, hβ0, hβ1, hβO⟩ :=
    exists_source_disk_arc hJ w PE hZE hcl hf0 hf1 ht01 hiso0 hiso1 hU hEU hθi hθE hθ0 hθ1
      hO hG hθG hGO hs0O hs1O
  have hsubD : w.param '' Set.Icc t0 t1 ⊆ D := by
    rw [← hZE]
    exact fun x hx ↦ hED hx.2
  obtain ⟨src, hsrc, hsrc0, hsrc1⟩ := source_properArc w PD ht01 hsubD hf0D hf1D hintD
  obtain ⟨tgt, htg0, htg1, htgO⟩ := targetArc_of_parallel PD hβi hβD hO hβO
  have hpE : W.left 0 ∈ E := by
    rw [hE]
    exact Or.inl (Or.inl (left_subset_carrier W ⟨0, rfl⟩))
  refine ⟨⟨D, PD, hDU, hUm.mono_left hDU, src, tgt, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hsrc, ← hZE]
    exact haD.symm
  · exact PD.chart.injective (Subtype.ext (hsrc0.trans (hβ0.symm.trans htg0.symm)))
  · exact PD.chart.injective (Subtype.ext (hsrc1.trans (hβ1.symm.trans htg1.symm)))
  · exact fun x hx ↦ (htgO hx).1
  · exact Set.disjoint_left.mpr (fun x hx hxb ↦ (htgO hx).2 hxb)
  · exact ⟨W.left 0, W.crossing_corner, hED hpE⟩


end Topo.PLBigonSurgery.G2
