import Topo.FareyArithmetic
import Topo.IndependentDeletion

/-! Contract the finite-height Farey stages by deleting one independent layer. -/
noncomputable section
open Topology Convexity
namespace Topo.Farey
open Topo.Complex
local instance fareyContractDecidableEq : DecidableEq Vertex := Classical.decEq _

theorem height_le_one (v : Vertex) (hv : height v ≤ 1) : v = zero ∨ v = infinity := by
  have hprim := (primitive_iff_gcd v.1).mp v.2.1
  have hcases : v.1.1.natAbs = 0 ∨ v.1.2.natAbs = 0 := by dsimp [height] at hv; omega
  rcases hcases with hp | hq
  · have hp0 : v.1.1 = 0 := by simpa using hp
    have hq1 : v.1.2.natAbs = 1 := by simpa [hp0] using hprim
    have hqpos := v.2.2.1
    have hqeq : v.1.2 = 1 := by rcases Int.natAbs_eq_iff.mp hq1 with h | h <;> omega
    exact Or.inl (Subtype.ext (Prod.ext hp0 hqeq))
  · have hq0 : v.1.2 = 0 := by simpa using hq
    exact Or.inr (Subtype.ext (Prod.ext (v.2.2.2 hq0) hq0))

theorem stage_one : stage 1 = simplexOn {zero, infinity} := by
  apply ext_faces
  ext s
  constructor
  · intro hs v hv
    simpa only [Finset.mem_insert, Finset.mem_singleton] using height_le_one v (hs.2 v hv)
  · intro hs
    refine ⟨complex.downward (hs.trans (by simp [Finset.subset_iff])) initial_triangle, ?_⟩
    intro v hv
    change height v ≤ 1
    rcases (show v = zero ∨ v = infinity by simpa using hs hv) with rfl | rfl <;>
      norm_num [height, zero, infinity]

theorem contractible_stage_one : ContractibleSpace (stage 1).Realization := by
  rw [stage_one]
  apply contractible_of_coneVertex (a := zero)
  exact fun s hs ↦ Finset.insert_subset (by simp) hs

theorem parents_link (n : ℕ) (v : Vertex) (hv : height v = n + 2)
    (hvertex : {v} ∈ (stage (n + 2)).faces) :
    ∃ a b : Vertex, (stage (n + 2)).link v hvertex = simplexOn {a, b} := by
  obtain ⟨a, b, hab, hAdj, ha, hb, hva, hvb, hparents⟩ := vertex_parents v (by omega)
  have htri : {v, a, b} ∈ complex.faces := by
    intro x hx y hy hxy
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
  refine ⟨a, b, ext_faces ?_⟩
  ext s
  constructor
  · intro hs w hw
    have hvw : v ≠ w := fun he ↦ hs.1 (he ▸ hw)
    have hAw : Adjacent v w := hs.2.1 v (by simp) w (Finset.mem_insert_of_mem hw) hvw
    have hwn : height w ≤ n + 2 := hs.2.2 w (Finset.mem_insert_of_mem hw)
    have hwl : height w < height v := by
      by_cases he : height w = height v
      · exact (no_same_height (by omega) he hAw).elim
      · omega
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hparents w hwl hAw
  · intro hs
    refine ⟨?_, ?_, ?_⟩
    · intro hvs
      rcases (show v = a ∨ v = b by simpa using hs hvs) with he | he
      · have : height v < height v := he ▸ ha
        omega
      · have : height v < height v := he ▸ hb
        omega
    · apply complex.downward _ htri
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · simp
      · rcases (show w = a ∨ w = b by simpa using hs hw) with rfl | rfl <;> simp
    · intro w hw
      change height w ≤ n + 2
      rcases Finset.mem_insert.mp hw with rfl | hw
      · omega
      · rcases (show w = a ∨ w = b by simpa using hs hw) with rfl | rfl <;> omega

theorem layer_independent (n : ℕ) :
    (stage (n + 2)).IndependentVertices {v | height v = n + 2} := by
  intro a ha b hb hab hface
  apply no_same_height (v := a) (w := b) (by change height a = n + 2 at ha; omega)
    (by change height b = n + 2 at hb; change height a = n + 2 at ha; omega)
  exact (edge_iff a b hab).mp hface.1

theorem delete_layer (n : ℕ) :
    (stage (n + 2)).deletion {v | height v = n + 2} = stage (n + 1) := by
  apply ext_faces
  ext s
  constructor
  · rintro ⟨⟨hs, hle⟩, hne⟩
    refine ⟨hs, fun v hv ↦ ?_⟩
    have hh : height v ≤ n + 2 := hle v hv
    change height v ≤ n + 1
    have hn : height v ≠ n + 2 := hne v hv
    omega
  · rintro ⟨hs, hle⟩
    refine ⟨⟨hs, fun v hv ↦ (show height v ≤ n + 1 from hle v hv).trans (Nat.le_succ _)⟩, ?_⟩
    intro v hv he
    have hh : height v ≤ n + 1 := hle v hv
    change height v = n + 2 at he
    omega

theorem contractible_stage_successor (n : ℕ) [ContractibleSpace (stage (n + 1)).Realization] :
    ContractibleSpace (stage (n + 2)).Realization := by
  let D := (stage (n + 2)).strongDeformationRetract_deletion
    {v | height v = n + 2} (layer_independent n) (fun v hv hvertex ↦ by
      obtain ⟨a, b, he⟩ := parents_link n v hv hvertex
      rw [he]
      apply contractible_of_coneVertex (a := a)
      exact fun s hs ↦ Finset.insert_subset (by simp) hs)
  let : ContractibleSpace ((stage (n + 2)).deletion {v | height v = n + 2}).Realization := by
    rw [delete_layer]
    infer_instance
  exact D.contractible

theorem contractible_stages (n : ℕ) : ContractibleSpace (stage (n + 1)).Realization := by
  induction n with
  | zero => exact contractible_stage_one
  | succ n ih =>
    let : ContractibleSpace (stage (n + 1)).Realization := ih
    exact contractible_stage_successor n

/-- Farey weak realization is contractible. The proof uses explicit relative cones,
infinite block gluing, and FiniteContraction's directed-union theorem; no Whitehead theorem. -/
theorem contractible : ContractibleSpace complex.Realization :=
  contractible_of_stages contractible_stages

end Topo.Farey
