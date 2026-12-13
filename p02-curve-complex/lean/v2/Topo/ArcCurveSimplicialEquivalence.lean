import Topo.ArcCurveVertexEquivalence
import Topo.CurveContractibilityAssembly

/-! Proposition 6.1 assembled from the proved BranchedArcDictionary dictionary, the LiftForwardAdjacency/LiftReverseAdjacency
two-way adjacency theorem, and flagness. Its individually named inputs
include HR's arc-recovery content in this direct interface. The strengthened
main theorem derives HR from standard disk and twist inputs. No dictionary
bijection or adjacency equivalence is itself a parameter. The output uses
the exact ConditionalCurveContractibility ambient complexes. -/
noncomputable section
open Set Topology

namespace Topo.ClassicalCurveContractibility
open MarkedSphere GenusTwoDictionary GenusTwoCoverInputs
open TwistClassical SurfaceCurves ClassicalInputs
local instance : DecidableEq MarkedSphere.Vertex := Classical.decEq _
local instance : DecidableEq GenusTwo.Vertex := Classical.decEq _

/-- The LiftReverseAdjacency bridge now consumes actual proved BranchedArcDictionary objects and class injectivity. -/
theorem psi_adjacency_iff (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (a b : GenusTwoSphere.Vertex) (hab : a ≠ b) :
    GenusTwo.geometricIntersection (psi C hL hJ hA a).1 (psi C hL hJ hA b).1 ≤ 1 ↔
      GenusTwoSphere.Adjacent a b :=
  LiftReverseAdjacency.class_adjacency_iff C (nonloopLiftObjects C hL hJ hA)
    (liftClassInjective C hL hJ hA hBH hE hTC hHR) hcompat hT hL hMC hDCC hOCC
    a b _ _ (psi_liftRelation C hL hJ hA a) (psi_liftRelation C hL hJ hA b)
    (fun he ↦ hab (psi_injective C hL hJ hA hBH hE hTC hHR (Subtype.ext he)))

theorem dictionary_adjacency_iff (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (a b : GenusTwoSphere.Vertex) (hab : a ≠ b) :
    GenusTwo.geometricIntersection
      (dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC a).1
      (dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC b).1 ≤ 1 ↔
      GenusTwoSphere.Adjacent a b :=
  psi_adjacency_iff C hcompat hT hL hJ hA hBH hE hTC hHR hMC hDCC hOCC a b hab

/-- Equivalence on the actual singleton vertices of ConditionalCurveContractibility's X and KPrime. -/
def actualVertexEquiv (C : Cover) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses) :
    Complex.FaceVertex MarkedSphere.X ≃ Complex.FaceVertex GenusTwo.KPrime :=
  sphereVertexEquiv.trans
    ((dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC).trans curveVertexEquiv.symm)

/-- Edges include the diagonal singleton case; no intersection constraint is
imposed on a vertex with itself. Distinct vertices use the two-way dictionary. -/
theorem actualVertexEquiv_edge_iff (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (a b : Complex.FaceVertex MarkedSphere.X) :
    {a.1, b.1} ∈ MarkedSphere.X.faces ↔
      {(actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC a).1,
        (actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC b).1}
        ∈ GenusTwo.KPrime.faces := by
  classical
  by_cases hab : a = b
  · subst b
    exact iff_of_true (by simpa using a.2)
      (by simpa using (actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC a).2)
  · have hs : sphereVertexEquiv a ≠ sphereVertexEquiv b :=
      fun he ↦ hab (sphereVertexEquiv.injective he)
    have hd : dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC
        (sphereVertexEquiv a) ≠
        dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC (sphereVertexEquiv b) :=
      fun he ↦ hs ((dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC).injective he)
    change {(sphereVertexEquiv a).1, (sphereVertexEquiv b).1} ∈ MarkedSphere.X.faces ↔
      {(dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC (sphereVertexEquiv a)).1,
        (dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC (sphereVertexEquiv b)).1}
        ∈ GenusTwo.KPrime.faces
    rw [sphere_X_edge_iff, subtype_X_edge_iff _ _ hs, KPrime_edge_iff _ _ hd]
    exact (dictionary_adjacency_iff C hcompat hT hL hJ hA hBH hE hTC hHR hCC hMC
      hDCC hOCC (sphereVertexEquiv a) (sphereVertexEquiv b) hs).symm

/-- Proposition 6.1 for the exact ambient X of RealArcFlagness/ConditionalCurveContractibility and the full
nonseparating subcomplex KPrime. Inverses hold on all actual singleton faces. -/
def proposition61 (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates) :
    ConditionalCurveContractibility.Proposition61 :=
  Complex.simplicialEquiv_of_flag MarkedSphere.X_flag
    (SurfaceCurves.KPrime_flag (X := GenusTwo.Space))
    (sphereVertexEquiv.symm (sphereDefaultVertex hA))
    (actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC)
    (actualVertexEquiv_edge_iff C hcompat hT hL hJ hA hBH hE hTC hHR hCC hMC hDCC hOCC)

/-- On every actual source vertex the ambient map is precisely BranchedArcDictionary's Ψ. -/
theorem proposition61_toFun (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (a : GenusTwoSphere.Vertex) :
    (proposition61 C hcompat hT hL hJ hA hBH hE hTC hHR hCC hMC hDCC hOCC).toFun a.1 =
      (psi C hL hJ hA a).1 := by
  classical
  change (if ha : {a.1} ∈ MarkedSphere.X.faces then
    (actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC ⟨a.1, ha⟩).1
    else (actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC
      (sphereVertexEquiv.symm (sphereDefaultVertex hA))).1) = _
  rw [dite_eq_left ((sphere_X_singleton_iff a.1).mpr a.2)]
  rfl

/-- On every actual target vertex the ambient inverse is the dictionary inverse. -/
theorem proposition61_invFun (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (a : NonseparatingClass) :
    (proposition61 C hcompat hT hL hJ hA hBH hE hTC hHR hCC hMC hDCC hOCC).invFun a.1 =
      ((dictionaryVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC).symm a).1 := by
  classical
  change (if ha : {a.1} ∈ GenusTwo.KPrime.faces then
    ((actualVertexEquiv C hL hJ hA hBH hE hTC hHR hCC hMC).symm ⟨a.1, ha⟩).1
    else (sphereVertexEquiv.symm (sphereDefaultVertex hA)).1) = _
  rw [dite_eq_left ((nonseparating_iff_KPrime_singleton a.1).mp a.2)]
  rfl

/-- H_cone chooses ONE cover for both the dictionary and adjacency proofs. -/
def proposition61_of_classical (hH : ConeCompatibleCoverExists)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates) :
    ConditionalCurveContractibility.Proposition61 :=
  proposition61 hH.choose hH.choose_spec hT hL hJ hA hBH hE hTC hHR hCC hMC hDCC hOCC

/-- The same result on the subtype version of X used on the genus-two side. -/
def proposition61_subtype (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates) :
    Complex.SimplicialEquiv GenusTwoSphere.X GenusTwo.KPrime :=
  (sphereXEquiv hA).symm.trans
    (proposition61 C hcompat hT hL hJ hA hBH hE hTC hHR hCC hMC hDCC hOCC)

/-- Discharges the original GenusTwoCurveGeometry goal, including its opposite direction. -/
theorem proposition61_from_cover_inputs (hH : ConeCompatibleCoverExists)
    (hT : RelativeTameness) (hL : UnbranchedHomotopyLifting)
    (hJ : GenusTwoSphereClassical.Jordan) (hA : GenusTwoSphereClassical.ArcComplement)
    (hBH : BirmanHilden) (hE : EquivariantCollar) (hTC : TwistComparison)
    (hHR : HalfTwistRigidity) (hCC : ChangeCoordinates) (hMC : SymmetricMappingClasses)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates) :
    GenusTwoSphere.Proposition61 :=
  ⟨(proposition61_subtype hH.choose hH.choose_spec hT hL hJ hA
    hBH hE hTC hHR hCC hMC hDCC hOCC).symm⟩

end Topo.ClassicalCurveContractibility
