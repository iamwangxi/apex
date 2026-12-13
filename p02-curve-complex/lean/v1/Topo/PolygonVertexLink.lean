import Topo.PolygonRegularity

/-! The corner sectors have a single eight-cycle, in the order forced by the edge word. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwo

def nextCorner (k : Fin 8) : Fin 8 := mate (k - 1)
def cornerOrder : Fin 8 → Fin 8 := ![0, 5, 6, 7, 4, 1, 2, 3]

theorem cornerOrder_bijective : Function.Bijective cornerOrder := by decide

theorem cornerOrder_next (i : Fin 8) :
    nextCorner (cornerOrder i) = cornerOrder (i + 1) := by
  fin_cases i <;> rfl

theorem nextCorner_eight (k : Fin 8) : nextCorner^[8] k = k := by
  fin_cases k <;> rfl

theorem nextCorner_orbit (k : Fin 8) : ∃ i : Fin 8, nextCorner^[i.val] 0 = k := by
  fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

end Topo.GenusTwo
