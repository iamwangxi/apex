import Topo.Join
import Mathlib.Data.Int.GCD

/-! Farey vertices as canonical primitive integral vectors modulo sign. -/
noncomputable section
open Topology Convexity
namespace Topo.Farey
open Topo.Complex

abbrev Vec := ℤ × ℤ
def det (v w : Vec) : ℤ := v.1 * w.2 - v.2 * w.1
def Primitive (v : Vec) : Prop := ∃ w : Vec, det v w = 1
def Normalized (v : Vec) : Prop := 0 ≤ v.2 ∧ (v.2 = 0 → v.1 = 1)
def Vertex := {v : Vec // Primitive v ∧ Normalized v}
local instance fareyDecidableEq : DecidableEq Vertex := Classical.decEq _

def Adjacent (v w : Vertex) : Prop := (det v.1 w.1).natAbs = 1

theorem adjacent_iff (v w : Vertex) :
    Adjacent v w ↔ det v.1 w.1 = 1 ∨ det v.1 w.1 = -1 := by
  change (det v.1 w.1).natAbs = (1 : ℤ).natAbs ↔ _
  rw [Int.natAbs_eq_natAbs_iff]

theorem adjacent_symm {v w : Vertex} (h : Adjacent v w) : Adjacent w v := by
  have hd : det w.1 v.1 = -det v.1 w.1 := by simp [det]; ring
  simpa [Adjacent, hd] using h

theorem adjacent_irrefl (v : Vertex) : ¬ Adjacent v v := by simp [Adjacent, det, mul_comm]

/-- The flag complex of the determinant-one graph. Every canonical slope is an actual vertex. -/
def complex : Topo.Complex Vertex where
  faces := {s | ∀ v ∈ s, ∀ w ∈ s, v ≠ w → Adjacent v w}
  empty_mem := by simp
  downward hst ht := fun v hv w hw hne ↦ ht v (hst hv) w (hst hw) hne

theorem singleton_mem (v : Vertex) : {v} ∈ complex.faces := by simp [complex]

theorem isFlag : complex.IsFlag := by
  intro s hs v hv w hw hne
  exact hs v hv w hw v (by simp) w (by simp) hne

theorem edge_iff (v w : Vertex) (hne : v ≠ w) :
    {v, w} ∈ complex.faces ↔ Adjacent v w := by
  constructor
  · intro h
    exact h v (by simp) w (by simp) hne
  · intro h x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h
    · exact adjacent_symm h
    · exact (hxy rfl).elim

/-- Integral determinant identity; it gives a short parity obstruction to a four-clique. -/
theorem plucker (a b c d : Vec) :
    det a b * det c d = det a c * det b d - det a d * det b c := by
  simp [det]
  ring

theorem no_four_clique (a b c d : Vertex)
    (hab : Adjacent a b) (hac : Adjacent a c) (had : Adjacent a d)
    (hbc : Adjacent b c) (hbd : Adjacent b d) (hcd : Adjacent c d) : False := by
  have hp := plucker a.1 b.1 c.1 d.1
  rcases (adjacent_iff a b).mp hab with hab | hab <;>
    rcases (adjacent_iff a c).mp hac with hac | hac <;>
    rcases (adjacent_iff a d).mp had with had | had <;>
    rcases (adjacent_iff b c).mp hbc with hbc | hbc <;>
    rcases (adjacent_iff b d).mp hbd with hbd | hbd <;>
    rcases (adjacent_iff c d).mp hcd with hcd | hcd <;>
    norm_num [hab, hac, had, hbc, hbd, hcd] at hp

def infinity : Vertex := ⟨(1, 0), ⟨⟨(0, 1), by norm_num [det]⟩, by norm_num [Normalized]⟩⟩
def zero : Vertex := ⟨(0, 1), ⟨⟨(-1, 0), by norm_num [det]⟩, by norm_num [Normalized]⟩⟩
def one : Vertex := ⟨(1, 1), ⟨⟨(0, 1), by norm_num [det]⟩, by norm_num [Normalized]⟩⟩

theorem initial_triangle : {zero, one, infinity} ∈ complex.faces := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact (hab rfl).elim | norm_num [Adjacent, det, zero, one, infinity]

def height (v : Vertex) : ℕ := v.1.1.natAbs + v.1.2.natAbs
def stage (n : ℕ) : Topo.Complex Vertex := complex.full {v | height v ≤ n}

theorem stage_mono {m n : ℕ} (hmn : m ≤ n) : (stage m).faces ⊆ (stage n).faces :=
  fun _ h ↦ ⟨h.1, fun v hv ↦ (h.2 v hv).trans hmn⟩

theorem stage_exhaustion (s : Finset Vertex) :
    s ∈ complex.faces ↔ ∃ n, s ∈ (stage n).faces := by
  constructor
  · intro hs
    exact ⟨s.sup height, hs, fun v hv ↦ Finset.le_sup (f := height) hv⟩
  · exact fun ⟨_, hs⟩ ↦ hs.1

/-- The topology step is unconditional once the arithmetic stage contractions are available. -/
theorem contractible_of_stages
    (h : ∀ n : ℕ, ContractibleSpace (stage (n + 1)).Realization) :
    ContractibleSpace complex.Realization := by
  apply contractible_of_increasing_union complex (fun n : ℕ ↦ stage (n + 1))
  · exact fun _ _ hmn ↦ stage_mono (Nat.add_le_add_right hmn 1)
  · intro s
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := (stage_exhaustion s).mp hs
      exact ⟨n, stage_mono (Nat.le_succ n) hn⟩
    · exact fun ⟨_, hs⟩ ↦ hs.1
  · exact h

end Topo.Farey
