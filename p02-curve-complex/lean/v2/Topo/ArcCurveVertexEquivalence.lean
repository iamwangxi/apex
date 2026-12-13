import Topo.ArcCurveFlagEquivalence
import Topo.SphereGoodLinkFlag
import Topo.TwistDictionaryInjectivity
import Topo.LiftReverseAdjacencyDictionaryBridge

/-! The two sphere X's have identical actual vertices and identical edges.
KPrime is the full nonseparating subcomplex of K, with its original ambient
curve-class type. No paper conclusion is an input to these identifications. -/
noncomputable section
open Set Topology

namespace Topo.ClassicalCurveContractibility
open MarkedSphere GenusTwoDictionary GenusTwoCoverInputs
open TwistClassical SurfaceCurves
local instance : DecidableEq MarkedSphere.Vertex := Classical.decEq _
local instance : DecidableEq GenusTwoSphere.Vertex := Classical.decEq _
local instance : DecidableEq GenusTwo.Vertex := Classical.decEq _

@[simp] theorem sphere_X_singleton_iff (v : MarkedSphere.Vertex) :
    {v} ∈ MarkedSphere.X.faces ↔ ¬ v.Loop := by
  classical
  simp [MarkedSphere.mem_X]

/-- Removing unused loop ambient values identifies precisely the vertices of
RealArcFlagness's X with the non-loop essential-arc subtype used by GenusTwoCurveGeometry/BranchedArcDictionary/LiftForwardAdjacency/LiftReverseAdjacency. -/
def sphereVertexEquiv : Complex.FaceVertex MarkedSphere.X ≃ GenusTwoSphere.Vertex where
  toFun a := ⟨a.1, (sphere_X_singleton_iff a.1).mp a.2⟩
  invFun a := ⟨a.1, (sphere_X_singleton_iff a.1).mpr a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sphere_X_edge_iff (a b : GenusTwoSphere.Vertex) :
    {a.1, b.1} ∈ MarkedSphere.X.faces ↔ {a, b} ∈ GenusTwoSphere.X.faces := by
  classical
  constructor
  · intro h x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h.2 x.1 (by simp) y.1 (by simp) (fun hh ↦ hxy (Subtype.ext hh))
    · exact h.2 x.1 (by simp) y.1 (by simp) (fun hh ↦ hxy (Subtype.ext hh))
    · exact (hxy rfl).elim
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact a.2
      · exact b.2
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact h a (by simp) b (by simp) (fun hh ↦ hxy (congrArg Subtype.val hh))
      · exact h b (by simp) a (by simp) (fun hh ↦ hxy (congrArg Subtype.val hh))
      · exact (hxy rfl).elim

theorem subtype_X_edge_iff (a b : GenusTwoSphere.Vertex) (hab : a ≠ b) :
    {a, b} ∈ GenusTwoSphere.X.faces ↔ GenusTwoSphere.Adjacent a b := by
  classical
  constructor
  · exact fun h ↦ h a (by simp) b (by simp) hab
  · intro h x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact h
    · exact GenusTwoSphere.adjacent_symm h
    · exact (hxy rfl).elim

/-- A concrete default non-loop vertex for extending maps to unused values. -/
def sphereDefaultVertex (hA : GenusTwoSphereClassical.ArcComplement) :
    GenusTwoSphere.Vertex :=
  arcVertex hA ClassicalInputs.quarterArc
    (ClassicalInputs.quarterArc.nonloop_iff_segment.mpr ⟨ClassicalInputs.quarterWitness⟩)

/-- Natural simplicial identification of the ambient and subtype versions of X. -/
def sphereXEquiv (hA : GenusTwoSphereClassical.ArcComplement) :
    Complex.SimplicialEquiv MarkedSphere.X GenusTwoSphere.X :=
  Complex.simplicialEquiv_of_flag MarkedSphere.X_flag GenusTwoSphere.X_flag
    (sphereVertexEquiv.symm (sphereDefaultVertex hA))
    (sphereVertexEquiv.trans
      { toFun := fun a ↦ ⟨a, GenusTwoSphere.X_singleton a⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    (fun a b ↦ sphere_X_edge_iff (sphereVertexEquiv a) (sphereVertexEquiv b))

/-- KPrime is exactly K restricted to nonseparating classes. -/
theorem KPrime_eq_full :
    GenusTwo.KPrime = GenusTwo.K.full {v | ¬ Separating v} := rfl

def curveVertexEquiv : Complex.FaceVertex GenusTwo.KPrime ≃ NonseparatingClass where
  toFun a := ⟨a.1, (nonseparating_iff_KPrime_singleton a.1).mpr a.2⟩
  invFun a := ⟨a.1, (nonseparating_iff_KPrime_singleton a.1).mp a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem KPrime_edge_iff (a b : NonseparatingClass) (hab : a ≠ b) :
    {a.1, b.1} ∈ GenusTwo.KPrime.faces ↔
      GenusTwo.geometricIntersection a.1 b.1 ≤ 1 := by
  classical
  rw [SurfaceCurves.KPrime_mem,
    SurfaceCurves.C1_edge_iff (fun hh ↦ hab (Subtype.ext hh))]
  simp [a.2, b.2]

/-- BranchedArcDictionary's literal non-loop dictionary on the essential-vertex carrier. -/
def dictionaryVertexEquiv (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    GenusTwoSphere.Vertex ≃ NonseparatingClass :=
  (nonloopClassEquiv hA).symm.trans
    (nonloopDictionaryEquiv C hL hJ hA hBH hE hTC hHR hCC hMC)

@[simp] theorem dictionaryVertexEquiv_apply (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (a : GenusTwoSphere.Vertex) :
    dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC a = psi C hL hJ hA a := rfl

/-- BranchedArcDictionary's chosen representative gives precisely LiftForwardAdjacency/LiftReverseAdjacency's full-preimage graph. -/
theorem psi_liftRelation (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (a : GenusTwoSphere.Vertex) : LiftForwardAdjacency.LiftRelation C a.1.1 (psi C hL hJ hA a).1 := by
  refine ⟨a.1.rep.1, GenusTwoPreimages.arcPreimageCurve C hL hJ hA a.1.rep.1
    (representative_nonloop a), ?_, rfl, rfl⟩
  exact congrArg Subtype.val a.1.rep_class

/-- Supply LiftReverseAdjacency's object interface from the actual BranchedArcDictionary map and its nonseparation. -/
theorem nonloopLiftObjects (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement) :
    LiftReverseAdjacency.NonloopLiftObjects C :=
  LiftReverseAdjacency.nonloopLiftObjects_of_map C hL (ClassicalInputs.arcNonseparation_to_sphere hA)
    (fun a ↦ (psi C hL hJ hA a).1)
    (psi_liftRelation C hL hJ hA) (fun a ↦ (psi C hL hJ hA a).2)

/-- Supply LiftReverseAdjacency's class injectivity from BranchedArcDictionary's proved injectivity. -/
theorem liftClassInjective (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) : LiftReverseAdjacency.LiftClassInjective C :=
  LiftReverseAdjacency.liftClassInjective_of_map C hL (fun a ↦ (psi C hL hJ hA a).1)
    (psi_liftRelation C hL hJ hA)
    (fun _ _ he ↦ psi_injective C hL hJ hA hBH hE hTC hHR (Subtype.ext he))

end Topo.ClassicalCurveContractibility
