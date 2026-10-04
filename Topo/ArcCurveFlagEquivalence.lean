import Topo.SimplicialEquiv

/-! Flag-complex transport on actual singleton vertices. Ambient values outside
the complexes are assigned a fixed vertex; inverse laws are proved precisely
on singleton faces, as required by `Complex.SimplicialEquiv`. -/
noncomputable section
open Set Topology

namespace Topo.Complex
universe u v
variable {V : Type u} {W : Type v}
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableEq W := Classical.decEq _

/-- Actual vertices, including their singleton-face certificates. -/
abbrev FaceVertex (K : Topo.Complex V) := {a : V // {a} ∈ K.faces}

/-- A map preserving singleton faces and distinct edges preserves every face
of a flag target. No simultaneous representative theorem is used here. -/
theorem map_faces_of_flag {K : Topo.Complex V} {L : Topo.Complex W}
    (hL : L.IsFlag) (f : V → W)
    (hv : ∀ a, {a} ∈ K.faces → {f a} ∈ L.faces)
    (he : ∀ a b, {a} ∈ K.faces → {b} ∈ K.faces → a ≠ b →
      {a, b} ∈ K.faces → {f a, f b} ∈ L.faces) :
    ∀ s ∈ K.faces, s.image f ∈ L.faces := by
  classical
  intro s hs
  apply hL
  intro x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  have hsa : {a} ∈ K.faces := K.downward (by simpa using ha) hs
  have hsb : {b} ∈ K.faces := K.downward (by simpa using hb) hs
  by_cases hab : a = b
  · subst b
    simpa using hv a hsa
  · exact he a b hsa hsb hab (K.downward (by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ha
      · obtain rfl := Finset.mem_singleton.mp hc
        exact hb) hs)

/-- An equivalence of the actual vertex graphs extends to a simplicial
equivalence of flag complexes. The default is only used off singleton faces. -/
def simplicialEquiv_of_flag {K : Topo.Complex V} {L : Topo.Complex W}
    (hK : K.IsFlag) (hL : L.IsFlag) (a₀ : FaceVertex K)
    (e : FaceVertex K ≃ FaceVertex L)
    (he : ∀ a b : FaceVertex K,
      {a.1, b.1} ∈ K.faces ↔ {(e a).1, (e b).1} ∈ L.faces) :
    SimplicialEquiv K L := by
  classical
  let f : V → W := fun a ↦ if ha : {a} ∈ K.faces then (e ⟨a, ha⟩).1 else (e a₀).1
  let g : W → V := fun b ↦ if hb : {b} ∈ L.faces then (e.symm ⟨b, hb⟩).1 else a₀.1
  have hf (a : V) (ha : {a} ∈ K.faces) : f a = (e ⟨a, ha⟩).1 := by
    simp [f, ha]
  have hg (b : W) (hb : {b} ∈ L.faces) : g b = (e.symm ⟨b, hb⟩).1 := by
    simp [g, hb]
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · apply map_faces_of_flag hL f
    · intro a ha
      rw [hf a ha]
      exact (e ⟨a, ha⟩).2
    · intro a b ha hb _ hab
      rw [hf a ha, hf b hb]
      exact (he ⟨a, ha⟩ ⟨b, hb⟩).mp hab
  · apply map_faces_of_flag hK g
    · intro b hb
      rw [hg b hb]
      exact (e.symm ⟨b, hb⟩).2
    · intro a b ha hb _ hab
      rw [hg a ha, hg b hb]
      apply (he (e.symm ⟨a, ha⟩) (e.symm ⟨b, hb⟩)).mpr
      simpa only [Equiv.apply_symm_apply] using hab
  · intro a ha
    rw [hf a ha, hg _ (e ⟨a, ha⟩).2]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨a, ha⟩)
  · intro b hb
    rw [hg b hb, hf _ (e.symm ⟨b, hb⟩).2]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨b, hb⟩)

namespace SimplicialEquiv

def symm {K : Topo.Complex V} {L : Topo.Complex W}
    (e : SimplicialEquiv K L) : SimplicialEquiv L K :=
  ⟨e.invFun, e.toFun, e.inv_mem, e.map_mem, e.right_inv, e.left_inv⟩

/-- Composition retains the inverse laws on actual vertices. -/
def trans {U : Type*} {K : Topo.Complex V} {L : Topo.Complex W} {M : Topo.Complex U}
    (e : SimplicialEquiv K L) (d : SimplicialEquiv L M) : SimplicialEquiv K M := by
  classical
  refine ⟨d.toFun ∘ e.toFun, e.invFun ∘ d.invFun, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simpa only [Finset.image_image] using d.map_mem _ (e.map_mem s hs)
  · intro s hs
    simpa only [Finset.image_image] using e.inv_mem _ (d.inv_mem s hs)
  · intro a ha
    have he : {e.toFun a} ∈ L.faces := by simpa using e.map_mem {a} ha
    simp only [Function.comp_apply, d.left_inv _ he, e.left_inv _ ha]
  · intro b hb
    have hd : {d.invFun b} ∈ L.faces := by simpa using d.inv_mem {b} hb
    simp only [Function.comp_apply, e.right_inv _ hd, d.right_inv _ hb]

end SimplicialEquiv

end Topo.Complex
