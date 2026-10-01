import Topo.FareyContractible

/-! Finite stages and the exact dimension bound. -/
noncomputable section
namespace Topo.Farey
open Topo.Complex
local instance fareyFiniteDecidableEq : DecidableEq Vertex := Classical.decEq _

theorem finite_height_vertices (n : ℕ) : Set.Finite {v : Vertex | height v ≤ n} := by
  have hraw : (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (0 : ℤ) n).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hpre : (Subtype.val ⁻¹' (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (0 : ℤ) n) : Set Vertex).Finite :=
    Set.Finite.preimage Subtype.val_injective.injOn hraw
  apply hpre.subset
  intro v hv
  have hpN : v.1.1.natAbs ≤ n := by change height v ≤ n at hv; dsimp [height] at hv; omega
  have hqN : v.1.2.natAbs ≤ n := by change height v ≤ n at hv; dsimp [height] at hv; omega
  have hpZ : (v.1.1.natAbs : ℤ) ≤ n := by exact_mod_cast hpN
  have hp : |v.1.1| ≤ (n : ℤ) := by simpa only [Int.natCast_natAbs] using hpZ
  have hqZ : (v.1.2.natAbs : ℤ) ≤ n := by exact_mod_cast hqN
  have hq : |v.1.2| ≤ (n : ℤ) := by simpa only [Int.natCast_natAbs] using hqZ
  exact ⟨abs_le.mp hp, v.2.2.1, (abs_le.mp hq).2⟩

theorem finite_stage_faces (n : ℕ) : (stage n).faces.Finite := by
  let S := (finite_height_vertices n).toFinset
  apply S.powerset.finite_toSet.subset
  intro s hs
  apply Finset.mem_powerset.mpr
  intro v hv
  exact (finite_height_vertices n).mem_toFinset.mpr (hs.2 v hv)

theorem face_card_le_three (s : Finset Vertex) (hs : s ∈ complex.faces) : s.card ≤ 3 := by
  by_contra hn
  have hcard : 4 ≤ s.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have hca := Finset.card_erase_add_one ha
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase a).card)
  have hcb := Finset.card_erase_add_one hb
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((s.erase a).erase b).card)
  have hcc := Finset.card_erase_add_one hc
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((s.erase a).erase b).erase c).card)
  have hbs := (Finset.mem_erase.mp hb).2
  have hcs := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hds := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
  have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1.symm
  have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).1.symm
  have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
  have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1.symm
  have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
  exact no_four_clique a b c d (hs a ha b hbs hab) (hs a ha c hcs hac)
    (hs a ha d hds had) (hs b hbs c hcs hbc) (hs b hbs d hds hbd) (hs c hcs d hds hcd)

theorem triangle_card : ({zero, one, infinity} : Finset Vertex).card = 3 := by
  have hz1 : zero ≠ one := by
    intro h
    have := congrArg (fun v : Vertex ↦ v.1.1) h
    norm_num [zero, one] at this
  have hzI : zero ≠ infinity := by
    intro h
    have := congrArg (fun v : Vertex ↦ v.1.1) h
    norm_num [zero, infinity] at this
  have h1I : one ≠ infinity := by
    intro h
    have := congrArg (fun v : Vertex ↦ v.1.2) h
    norm_num [one, infinity] at this
  simp [hz1, hzI, h1I]

/-- Maximal possible face size is three, hence simplicial dimension is two. -/
theorem maximum_face_size :
    (∀ s ∈ complex.faces, s.card ≤ 3) ∧ ∃ s ∈ complex.faces, s.card = 3 :=
  ⟨face_card_le_three, ⟨{zero, one, infinity}, initial_triangle, triangle_card⟩⟩

theorem every_face_in_triangle (s : Finset Vertex) (hs : s ∈ complex.faces) :
    ∃ t ∈ complex.faces, s ⊆ t ∧ t.card = 3 := by
  by_cases hne : s.Nonempty
  · obtain ⟨v, hv, hmax⟩ := Finset.exists_mem_eq_sup s hne height
    have hbound : ∀ w ∈ s, height w ≤ height v := by
      intro w hw
      rw [← hmax]
      exact Finset.le_sup hw
    by_cases hV : 1 < height v
    · obtain ⟨a, b, hab, hAdj, ha, hb, hva, hvb, hparents⟩ := vertex_parents v hV
      have hvaN : v ≠ a := by intro he; have : height v < height v := he ▸ ha; omega
      have hvbN : v ≠ b := by intro he; have : height v < height v := he ▸ hb; omega
      refine ⟨{v, a, b}, ?_, ?_, by simp [hvaN, hvbN, hab]⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hva
        · exact hvb
        · exact adjacent_symm hva
        · exact (hxy rfl).elim
        · exact hAdj
        · exact adjacent_symm hvb
        · exact adjacent_symm hAdj
        · exact (hxy rfl).elim
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv]
        · have hAw : Adjacent v w := hs v hv w hw (Ne.symm hwv)
          have hwl : height w < height v := by
            have hle := hbound w hw
            by_cases he : height w = height v
            · exact (no_same_height hV he hAw).elim
            · omega
          rcases hparents w hwl hAw with rfl | rfl <;> simp
    · refine ⟨{zero, one, infinity}, initial_triangle, ?_, triangle_card⟩
      intro w hw
      rcases height_le_one w (by have := hbound w hw; omega) with rfl | rfl <;> simp
  · refine ⟨{zero, one, infinity}, initial_triangle, ?_, triangle_card⟩
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [he]

/-- All facets, not just a face of maximum size, are triangles. -/
theorem maximal_face_iff_card_three (s : Finset Vertex) (hs : s ∈ complex.faces) :
    (∀ t ∈ complex.faces, s ⊆ t → t = s) ↔ s.card = 3 := by
  constructor
  · intro hm
    obtain ⟨t, ht, hst, hc⟩ := every_face_in_triangle s hs
    simpa [hm t ht hst] using hc
  · intro hc t ht hst
    exact (Finset.eq_of_subset_of_card_le hst (by rw [hc]; exact face_card_le_three t ht)).symm

end Topo.Farey
