import Topo.FiniteNullContractible

/-! Explicit simplicial contiguity homotopies for the current weak realization.
No geometric surgery assertion is made in this module. -/

noncomputable section
open Topology Convexity

namespace Topo.Complex
universe u v
variable {V : Type u} {W : Type v} {K : Complex V} {L : Complex W}
local instance finiteSurgeryChainContiguityDecidableEqV : DecidableEq V := Classical.decEq V
local instance finiteSurgeryChainContiguityDecidableEqW : DecidableEq W := Classical.decEq W

namespace FiniteSurgeryChain

structure VertexMap (K : Complex V) (L : Complex W) where
  toFun : V → W
  map_face : ∀ s ∈ K.faces, s.image toFun ∈ L.faces

namespace VertexMap

def continuousMap (f : VertexMap K L) : C(K.Realization, L.Realization) :=
  ⟨realizationMap f.toFun f.map_face, continuous_realizationMap f.toFun f.map_face⟩

/-- The two images of each source face lie in one target face. -/
def Contiguous (f g : VertexMap K L) : Prop :=
  ∀ s ∈ K.faces, s.image f.toFun ∪ s.image g.toFun ∈ L.faces

def blend (x y : StdSimplex ℝ W) (t : unitInterval) : StdSimplex ℝ W :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

@[simp] theorem blend_zero (x y : StdSimplex ℝ W) : blend x y 0 = x := by
  simp [blend]

@[simp] theorem blend_one (x y : StdSimplex ℝ W) : blend x y 1 = y := by
  simp [blend]

theorem support_blend_subset (x y : StdSimplex ℝ W) (t : unitInterval) :
    (blend x y t).weights.support ⊆ x.weights.support ∪ y.weights.support := by
  classical
  rw [blend, StdSimplex.weights_convexCombPair]
  exact Finsupp.support_add.trans
    (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

theorem map_blend {Z : Type*} (f : W → Z) (x y : StdSimplex ℝ W)
    (t : unitInterval) :
    (blend x y t).map f = blend (x.map f) (y.map f) t :=
  (StdSimplex.isAffineMap_map ℝ f).map_convexCombPair
    (unitInterval.nonneg (unitInterval.symm t)) (unitInterval.nonneg t) (by simp) x y

def interpolate (f g : VertexMap K L) (h : f.Contiguous g)
    (p : K.Realization × unitInterval) : L.Realization :=
  ⟨blend (p.1.1.map f.toFun) (p.1.1.map g.toFun) p.2,
    L.downward ((support_blend_subset _ _ _).trans
      (Finset.union_subset_union Finsupp.mapDomain_support Finsupp.mapDomain_support))
      (h _ p.1.2)⟩

/-- Interpolation inside a single finite target simplex. -/
def faceBlend (s : Finset V) (f g : V → W)
    (p : StdSimplex ℝ s × unitInterval) :
    StdSimplex ℝ (s.image f ∪ s.image g : Finset W) :=
  blend
    (p.1.map (fun v ↦ ⟨f v.1,
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩))
    (p.1.map (fun v ↦ ⟨g v.1,
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩)⟩)) p.2

theorem continuous_faceBlend (s : Finset V) (f g : V → W) :
    Continuous (faceBlend s f g) := by
  classical
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ
    (s.image f ∪ s.image g : Finset W)).continuous_iff]
  apply continuous_pi
  intro v
  simp only [Function.comp_def, faceBlend, blend, StdSimplex.weights_convexCombPair,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    unitInterval.coe_symm_eq]
  have hf : Continuous (fun p : StdSimplex ℝ s × unitInterval ↦
      (p.1.map (fun a ↦ (⟨f a.1,
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩)⟩ :
          (s.image f ∪ s.image g : Finset W)))).weights v) :=
    (StdSimplex.continuous_weights_apply ℝ v).comp
      ((StdSimplex.continuous_map ℝ _).comp continuous_fst)
  have hg : Continuous (fun p : StdSimplex ℝ s × unitInterval ↦
      (p.1.map (fun a ↦ (⟨g a.1,
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩)⟩ :
          (s.image f ∪ s.image g : Finset W)))).weights v) :=
    (StdSimplex.continuous_weights_apply ℝ v).comp
      ((StdSimplex.continuous_map ℝ _).comp continuous_fst)
  fun_prop

theorem map_faceBlend (s : Finset V) (f g : V → W)
    (p : StdSimplex ℝ s × unitInterval) :
    (faceBlend s f g p).map Subtype.val =
      blend ((p.1.map Subtype.val).map f) ((p.1.map Subtype.val).map g) p.2 := by
  classical
  simp only [faceBlend, map_blend, StdSimplex.map_map]

/-- Joint continuity uses the product criterion for the weak topology;
local finiteness and finite source complexes are unnecessary. -/
theorem continuous_interpolate (f g : VertexMap K L) (h : f.Contiguous g) :
    Continuous (interpolate f g h) := by
  classical
  rw [K.continuous_prod_iff]
  intro s
  let t : L.Face := ⟨s.1.image f.toFun ∪ s.1.image g.toFun, h _ s.2⟩
  have he : (fun p : StdSimplex ℝ s.1 × unitInterval ↦
      interpolate f g h (K.faceInclusion s p.1, p.2)) =
      L.faceInclusion t ∘ faceBlend s.1 f.toFun g.toFun := by
    funext p
    exact Subtype.ext (map_faceBlend _ _ _ p).symm
  rw [he]
  exact (L.continuous_faceInclusion t).comp (continuous_faceBlend _ _ _)

def contiguityHomotopy (f g : VertexMap K L) (h : f.Contiguous g) :
    f.continuousMap.Homotopy g.continuousMap where
  toFun p := interpolate f g h (p.2, p.1)
  continuous_toFun := (continuous_interpolate f g h).comp continuous_swap
  map_zero_left _x := Subtype.ext (blend_zero _ _)
  map_one_left _x := Subtype.ext (blend_one _ _)

theorem Contiguous.homotopic {f g : VertexMap K L} (h : f.Contiguous g) :
    f.continuousMap.Homotopic g.continuousMap := ⟨contiguityHomotopy f g h⟩

end VertexMap
end FiniteSurgeryChain
end Topo.Complex
