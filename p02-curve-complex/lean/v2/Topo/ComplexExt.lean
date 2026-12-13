import Topo.WeakRealization

/-! Extensionality for complexes: a complex is determined by its faces.
Integration note: this single copy replaces identical lemmas from the RelativeConeRetraction and StratifiedContraction trial lines. -/

namespace Topo.Complex
universe u
variable {V : Type u}

@[ext] theorem ext_faces {K L : Topo.Complex V} (h : K.faces = L.faces) : K = L := by
  cases K
  cases L
  cases h
  rfl

end Topo.Complex
