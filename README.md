# Conditional Lean verification of the contractibility of the genus-two curve complex: strong deformation retraction of the real arc complex and the arc–curve correspondence

This repository constructs a **conditional strong deformation retraction of
the actual six-marked-sphere essential arc complex A onto X**, and derives
**conditional contractibility of the genus-two curve complex `C₁(S₂)`**.
The Chinese scope designation is “亏格二曲线复形可缩性的条件式 Lean 验证：真实弧复形强形变收缩与弧—曲线对应”.

<!-- BEGIN MAIN THEOREM SUMMARY -->
The configured main theorem `Topo.CurveComplexMain.genus_two_contractible` has **40 explicit textbook-level classical inputs**, in the ledger order. It has no Hatcher premise or project work specification. C5s and contractibility of the actual A are derived internally. The sphere interface `Topo.CurveComplexMain.strongDeformationRetraction_X` has 14 explicit classical inputs. Proposition 6.1 is constructed in Lean.
<!-- END MAIN THEOREM SUMMARY -->

<!-- BEGIN RELEASE STAGE -->
The 40-input assembly derives five former independent inputs internally. All 40 retained main inputs remain explicit classical assumptions; Hatcher, C5s and S are derived. Model certification, sharp dimension and X facet classification are included, within the limits below.
<!-- END RELEASE STAGE -->

All 40 inputs of the main theorem are the retained classical statements,
each with its recorded source and independent mathematical review. No Hatcher
premise, surgery work specification, or any of the five discharged inputs is
a main parameter. DiskAlexander and UnbranchedHomotopyLifting are proved
without premises. AnnulusIsotopy follows from the retained ClosedCurveBaer;
DiskSchoenflies and BoundaryPreservation follow from the retained
JordanSchoenflies. These three derivations reduce independent premises;
they do not prove ClosedCurveBaer or JordanSchoenflies unconditionally.

The fixed octagon model now has a constructed analytic complex atlas under
conformalChartedSpace, positive real derivative determinants for transitions,
a finite Mathlib CW structure with 1/4/1 cells, and Euler characteristic -2.
The classification theorem identifying every closed orientable genus-two
surface with this model remains external. Transport is proved for a supplied
homeomorphism; it does not construct that homeomorphism from classification.

Sharp conditional maximum face size 12 is proved for A and X (dimension 11);
X's maximal faces are precisely simple triangulations and all have 12 vertices.
The older contraction route may still use its retained coarse bound 1920.

Topological embedding/isotopy conventions and the ℕ∞ intersection infimum
remain explicit. The original simultaneous-realization route covers only zero
intersection; the Hatcher chain conditionally obtains finite-family pairwise
minima from FiniteSimultaneousMinimalPosition and uses positive base-arc
crossing minima for strict descent. The complete Theorem 3.13, §§3–5 and
Theorem 1.3, and §8's spectral-sequence argument are not covered. Remaining
classical inputs have no unconditional Lean instances here; full verification
of the paper is unfinished.

The reference is Apex Intelligence, *The complex of curves pairwise intersecting
at most once is contractible in genus two*, the supplied 35-page
[paper](https://math.apexin.net/papers/curve-complex-genus-two.pdf), dated
11 September 2026. Its supplied PDF SHA-256 is
`d1eadd01f94e9af17ee9f5fb2ee1b05b326430f37296309fd9417340ea366fd4`.
The paper is not bundled. Packaging used local text and existing reviews;
this identifying PDF hash was supplied, not recomputed from a download.

## Main results

`Topo.CurveComplexMain.strongDeformationRetraction_X`
returns deformation data for the natural inclusion of X into A. Its homotopy
is jointly continuous, starts at the identity, ends in X, and fixes every point
of X at every time. The proof retracts onto `Y₀`, then transports the target
along the proved equality `Y₀ = X`.

`Topo.CurveComplexMain.genus_two_contractible` concludes
`ContractibleSpace Topo.GenusTwo.K.Realization`. The chain is
`A contractible → X contractible → K′ contractible → K contractible`.
The last step uses the proved independent-vertex deletion construction and
the conditional geometric derivations of Lemmas 6.4/6.6, with L and N now
constructed from the listed standard surface inputs. Budget, Cone, flagness, simultaneous realization, the uniform bound
and Theorem 6.8 are derived in Lean rather than extra final hypotheses.

The previously published 43-parameter theorem
`Topo.CurveComplexContractibility.genus_two_contractible` remains a
**retained intermediate interface**, receiving `curveS : GenusTwoInputs.TorusSlopes`
explicitly. The retained 44-parameter closed-torus theorem derives this S input from two
closed-torus premises through `Topo.CappedTorusBridge.torusSlopes_of_closedTorus`.
The alternative 43-parameter interface
`Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single`
packages them as `ClosedTorusSlopesH`. Independent review checked that
`ClosedTorusSlopesH` is equivalent to `ClosedTorusSlopes ∧ ClosedTorusCurveBaer`;
this is a single-premise packaging with no extra strength. Those retained 44/43/43 interfaces
have the same first 42 parameters and conclusion, checked by Lean. The configured
main theorem has its own separate telescope audit.

The retained 34-parameter direct theorem
`Topo.CurveComplexContractibility.genus_two_contractible_direct` receives
C1e, C4d, HR, L and N directly; its transfer chain is
`Topo.CurveComplexContractibility.conditional_contractibility_chain_direct`.
The earlier 35-parameter theorem
`Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical`
and 26-parameter theorem
`Topo.ConditionalCurveContractibility.genus_two_contractible` remain as
**superseded intermediate interfaces**, with their original loop-filling
hypotheses visible in the printed types. The 26-parameter interface also
assumes Proposition 6.1. These types are not the strengthened main theorem's
premises. The retained `OpenEdgeFlatness` assembly has 33 inputs and removes
only C1e from the direct interface.

## Sharp dimension and X facet classification

`Topo.ArcFaceSharpBound.face_card_le_twelve` bounds every A face by 12.
`Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size` also
exhibits a 12-vertex A face. `Topo.ArcComplexDimension.X_maximum_face_size`
proves the analogous sharp result for X, hence dimension 11 in the maximum
face-cardinality-minus-one sense. `maximal_iff_triangulation` identifies
X's facets with simple sphere triangulations on the six marks;
`maximal_face_card_eq_twelve` proves all those facets have 12 vertices.
These are conditional geometric results with their precise retained inputs
machine printed in README. They do not classify all A facets.

The retained older retraction proof still uses the coarse 1920 bound; this
does not invalidate the separately proved sharp 12 bound. The sharp stage
identity is `Topo.ArcFaceSharpBound.stage_twelve_eq_arcComplex`.

## Correspondence with the paper

“Proved” means the indicated abstract/model theorem or a construction from the
listed inputs. “Conditional” identifies its remaining premises.

| Paper item | Proved | Conditional | Unfinished |
| --- | --- | --- | --- |
| Fixed octagon model | Analytic conformal atlas, positive transition determinants, finite Mathlib CW cells 1/4/1, Euler characteristic -2 | Unconditional model certification | General surface classification remains external |
| Definition 2.3 | Unit sphere in ℝ³, six labelled marks, embedded segment/based-circle subsets, essentiality and mark-fixing ambient-isotopy quotient | Classical topology is used only by subsequent results | Full smooth/topological comparison for the paper |
| Observation 2.4 | Nonloop essentiality and inessential-loop classification from arc nonseparation | `ArcNonseparation` | Classical instance |
| Definition 2.5 | A uses actual simultaneous representatives; X is the intended nonloop flag graph with unequal endpoint pairs; finite/relative realization, A flagness and `Y₀ = X` | Tameness, graph general position, bigon criterion and spectator surgery | Unconditional instances; full geodesic/minimum-intersection Theorem 3.13 not claimed |
| §6.1, Proposition 6.1 | Actual vertex equivalence, both adjacency directions, flag assembly and `SimplicialEquiv X KPrime` | Retained cover/coordinate/twist inputs plus proved homotopy lifting; Jordan/arc facts; HR derived | Unconditional classical instances; full intersection formula is not claimed |
| §6.1, Proposition 6.2 | Conditional sharp maximum face size 12 for A and X, hence dimension 11; X facets exactly simple triangulations | Retained sphere inputs, with Alexander supplied by its unconditional proof | Unconditional remaining classical instances; not all A facets classified |
| §6.2, Lemmas 6.4/6.6 | Conditional separating independence and actual links identified with Farey * Farey; Farey contractibility and joins | Standard surface inputs derive L/N; proved capping bridge derives S from closed-torus statements | Precise classical instances |
| §6.2, Corollary 6.5, Proposition 6.7, Theorem 6.8 | Independent-vertex star/deletion identities, relative cone deformation, weak-topology gluing and actual conditional K → K′ bridge | Derived separating independence and link identifications | Unconditional geometry; no extra Theorem 6.8 premise |
| §8, Definitions 8.2/8.4 and Lemmas 8.3/8.5/8.6 | Filtration identities plus sharp stage-twelve equality with A | Conditional geometric inputs; sharp face bound 12 | Relative chains and spectral sequence remain unverified |
| §8, Proposition 8.7 and spectral sequence | Replacement direct strong-deformation-retraction route | Real Budget/Cone built from named inputs | **Relative chains, spectral sequence, convergence and homology argument not verified** |
| §9, objects/gaps and Lemmas 9.5–9.14 | All-retained-subset dictionaries, object separation/boundary shape, gap counts, freedom/cleanliness and real good-face Jordan patches | C1/C1r/corrected C3/C2a; C1e proved; Legal uses C4i and BasedLoopIsotopySplit | Unconditional classical instances |
| §9, Lemma 9.15 / Corollary 9.16 | Independent ribbon Budget/numerical corollary and real positive-layer Budget | Sphere classical inputs; no Budget provider | Unconditional instances |
| §10.2, Lemmas 10.2/10.4 | Standard disc coordinates, punctured-disc ℤ path classes and real Jordan-chart coverage/soundness | C4m/point transport; **C4d derived from the two standard disk inputs** | Classical isotopy instances; ordinary path uniqueness alone is insufficient |
| §10.3–10.4, Lemmas 10.5/10.6/10.8 | Clean endpoint exclusions, original-graph localization, local/global compatibility, genuine good-link cone and A → X strong retraction | 14 sphere classical inputs | Remaining inputs; no global Chart/Cone provider |
| Genus-two conclusion | Complete conditional implication to `ContractibleSpace K.Realization` | **40 explicit inputs**, all retained classical statements | Classical Lean instances; not full-paper verification |

## Classical inputs, review history and limits

The main sphere inputs include relative tameness, PL regular neighborhoods,
corrected planar complements, Jordan–Schoenflies, arc nonseparation, proper
interior-endpoint, split based-loop and mixed-endpoint isotopy, two standard
disk inputs, labelled point transport, graph general position, bigon criterion
and ProperDiskArcSchoenflies plus the proved DiskAlexander deriving spectator surgery. C1e is proved and C4d derived. The curve route uses the
listed closed-surface and eight standard subsurface inputs to derive L and N;
the proved capping bridge derives TorusSlopes from ClosedTorusCurveBaer and
ClosedTorusSlopes. Their textbook conversion limits remain explicit.
[DEPENDENCIES](docs/DEPENDENCIES.md) explains every argument and its use;
[CLASSICAL-INPUTS](docs/CLASSICAL-INPUTS.md) records sphere source applicability
and counterexamples; [PARAMETER-TYPES](docs/PARAMETER-TYPES.md) prints the input
definitions directly from Lean.

**Old C3, C4i and C4d were independently found false, then corrected.** C3 now
permits per-band side choices. C4i requires every intermediate arc interior to
avoid all marks. C4d requires exactly two interior marks. Corrected statements
were independently judged true, as were new C1e, `BigonSurgeryWithSpectators`
and compatible-square-chart specifications. These are existing independent model
review judgments, not Lean instances or human expert certification. Compatible square charts are now a main-theorem input.

EquivariantCollar, TwistComparison and the historical HalfTwistRigidity
specification were independently reviewed as **true as literally stated in
Lean, with no counterexample or hidden parameter found** ([independent twist review](docs/REVIEWS.md#twist-inputs)).
HR, previously carrying the arc-recovery step of paper Lemma 4.10(ii), is now
derived from the four standard disk/twist inputs ([two-point disk/twist review](docs/REVIEWS.md#two-point-disk-twist)).
E has no directly matching original theorem: its standard two-branch-point
quotient-disc/annulus construction is locally corroborated by Farb–Margalit.
TC covers nonorientable surfaces as well; the book's orientable version needs
a supplementary local annulus argument. Epstein Theorem 3.1 requires boundary
endpoints and cannot directly replace the two-interior-endpoint HR case.
The retained older twist sanity check proves only mark exchange and
nonidentity. The new concrete generator and square normal-form interfaces
are separately reviewed; their source conversions and Lean instances remain
pending as recorded in the ledger.

C4d, HR, L, N, S, C5s and contractibility of the actual A are conditional Lean derivations; their premises and source limits are recorded in the ledger.

## Octagon model certification and transport

The actual fixed quotient carries a constructed analytic complex atlas:
`Topo.GenusTwo.AnalyticTransitions.spaceAnalyticManifold` states
IsManifold 𝓘(ℂ) ω Space under conformalChartedSpace.
`Topo.GenusTwo.AnalyticTransitions.conformalAtlas_transition_real_det_pos`
proves positivity of real transition derivatives on overlaps, certifying the
orientation of this atlas. The finite Mathlib CW structure is
`Topo.GenusTwo.CWCertification.spaceCWComplex`, with 1/4/1 cells;
`Topo.GenusTwo.OctagonCells.finiteCellDecomposition` supplies the
finite cell certificate and `eulerCharacteristic_eq` gives -2.
These results supplement the constructed compact/Hausdorff quotient topology.

`Topo.CurveComplexMain.genus_two_contractible_of_homeomorph`
transports contractibility to SurfaceCurves.C1 X for any supplied
X ≃ₜ GenusTwo.Space, using the same 40 classical inputs. Space/type/topology
and the homeomorphism are structural data in addition to these 40 inputs.
Classification of all closed orientable genus-two surfaces is still an
external fact; no such general classification theorem is proved here.


Representatives are **topological embeddings** and crossings are topological
transverse crossings; comparison with smooth conventions remains a classical
conversion. Geometric intersection numbers take values in **ℕ∞**, with an
empty candidate spectrum giving infinity. The project's original simultaneous-realization route covers only **pairwise zero intersection**. The Hatcher chain additionally assumes FiniteSimultaneousMinimalPosition and conditionally obtains finite-family pairwise minima through `Topo.MarkedSphere.JointMinimalPosition.exists_pairwise_minimal`. Joint representatives attain minimal positive crossing counts against the fixed base arc; `Topo.MarkedSphere.HatcherSurgery.FiniteFirstCut.retained_strict_bound` uses these for strict surgery descent. The complete paper Theorem 3.13 is not verified.
`BasedLoopIsotopySplit` is the seventh main input. Both fields were independently
reviewed as true, with Epstein (1966) §1.7, §4.1, Appendix A1 and common
compact-support extension as provenance. The split is a proof route, not a
repair of an old C4l judged false: the old unoriented-image specification was
reviewed true. The completed Legal route uses the split directly.

## Independent statements and full machine types

[Statements.lean](Statements.lean) imports **only Mathlib**, freezing five
independently readable propositions: independent deletion, joins with a
contractible factor, Farey contractibility, standard punctured-disc path
classification and finite ribbon Budget. The checking theorems in
[StatementVerification.lean](Topo/StatementVerification.lean) prove these exact
statements using project proofs. Ribbon definitions are shared verbatim through
the statement file. See [STATEMENTS](docs/STATEMENTS.md).

This block is generated from elaborated Lean types with named Pi binders. It
includes **complete types** of the sphere retraction, the 40-parameter main
result, its Proposition 6.1 construction and retained auxiliary declarations.
Verification compares every character with fresh machine output.

<!-- BEGIN MACHINE-CHECKED TYPES -->

```text
CurveCoreVerification.independentDeletion_verified :
∀ (V : Type u) (K : CurveCoreStatement.Complex V) (S : Set V),
  (∀ a ∈ S, ∀ b ∈ S, a ≠ b → {a, b} ∉ K.faces) →
    (∀ (a : V) (_hSa : a ∈ S) (ha : {a} ∈ K.faces), ContractibleSpace (K.link a ha).Realization) →
      K.StrongRetracts (K.full Sᶜ)

CurveCoreVerification.joinContractible_verified :
∀ (V : Type u) (W : Type v) (K : CurveCoreStatement.Complex V) (L : CurveCoreStatement.Complex W),
  ContractibleSpace K.Realization → ContractibleSpace (K.join L).Realization

CurveCoreVerification.fareyContractible_verified :
ContractibleSpace CurveCoreStatement.Farey.complex.Realization

CurveCoreVerification.puncturedDiskClassification_verified :
∃ (reps : ℤ → Path CurveCoreStatement.Disk.boundaryPoint CurveCoreStatement.Disk.targetPoint),
  (∀ (n : ℤ) (t : ↑unitInterval), ↑((reps n) t) = CurveCoreStatement.Disk.representative n t) ∧
    Function.Bijective fun (n : ℤ) => Path.Homotopic.Quotient.mk (reps n)

CurveCoreVerification.ribbonBudget_verified :
∀ (E F : Type) [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F] [inst_3 : DecidableEq F] [Nonempty E]
  (M : Topo.Budget.Map E F),
  M.ObjectPlanarity → M.Legal → M.PureBad → ∃ (r : Finset (Topo.Budget.Atom E F)), M.GoodFace r

Topo.BadFiltration.nonempty_strongDeformationRetraction :
∀ {V : Type u} {A : Topo.Complex V} (F : Topo.BadFiltration A) (N : ℕ) (hcone : F.ConeHypothesis)
  (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.BadFiltration.stage_subset F 0))

Topo.BadFiltration.twelveStepRetraction :
{V : Type u} →
  {A : Topo.Complex V} →
    (F : Topo.BadFiltration A) →
      (hcone : F.ConeHypothesis) →
        (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ 12) →
          Topo.Complex.StrongDeformationRetract (Topo.BadFiltration.stage_subset F 0)

Topo.BadFiltration.good_contractible :
∀ {V : Type u} {A : Topo.Complex V} (F : Topo.BadFiltration A) (N : ℕ) (hcone : F.ConeHypothesis)
  (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N) [ContractibleSpace A.Realization],
  ContractibleSpace (F.stage 0).Realization

Topo.Budget.Map.budget :
∀ {E : Type u_1} {F : Type u_2} [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F]
  [inst_3 : DecidableEq F] (M : Topo.Budget.Map E F) (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad)
  [Nonempty E], ∃ (r : Finset (Topo.Budget.Atom E F)), M.GoodFace r

Topo.Budget.Map.used_le_four :
∀ {E : Type u_1} {F : Type u_2} [inst : Fintype E] [inst_1 : DecidableEq E] [inst_2 : Fintype F]
  [inst_3 : DecidableEq F] (M : Topo.Budget.Map E F) (P : M.ObjectPlanarity) (hl : M.Legal) (hb : M.PureBad)
  [Nonempty E], (M.used Finset.univ).card ≤ 4 ∧ 2 ≤ M.unused.card

Topo.Budget.budget_for_stratum :
∀ {V : Type u} [inst : DecidableEq V] {A : Topo.Complex V} (loop : V → Prop) (ends : V → Finset Topo.Budget.Mark)
  {R : Type u_1} [inst_1 : Fintype R] [inst_2 : DecidableEq R] (s : Finset V) (hne : s.Nonempty)
  (M : Topo.Budget.Map (Topo.Budget.LocalEdge s) R) (hloop : ∀ (e : Topo.Budget.LocalEdge s), M.Loop e ↔ loop ↑e)
  (hends : ∀ (e : Topo.Budget.LocalEdge s), M.ends e = ends ↑e)
  (hb : (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s) (P : M.ObjectPlanarity) (hl : M.Legal),
  ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge s) R)), M.GoodFace r

Topo.DiskArc.Geometry.puncturedDisk_class_equiv :
ℤ ≃ Path.Homotopic.Quotient Topo.DiskArc.Geometry.diskBoundaryPoint Topo.DiskArc.Geometry.diskTargetPoint

Topo.DiskArc.Geometry.simpleSpokeClass_equiv :
Topo.DiskArc.Geometry.SimpleSpokeClass ≃ ℤ

Topo.DiskArc.Geometry.simpleCore_class_unique :
∀ (a : Topo.DiskArc.Geometry.SimpleCoreClass), a = Topo.DiskArc.Geometry.geometricCore

Topo.DiskArc.Geometry.simpleSpoke_core_disjoint :
∀ (a : Topo.DiskArc.Geometry.SimpleSpokeClass),
  ∃ (w : Topo.DiskArc.Geometry.SimpleSpoke),
    ⟦w⟧ = a ∧ ∀ (s t : ↑unitInterval), ↑t < 1 → ↑(Topo.DiskArc.Geometry.standardSimpleCore.path s) ≠ ↑(w.path t)

Topo.Farey.contractible :
ContractibleSpace Topo.Farey.complex.Realization

Topo.Complex.contractible_join :
∀ {V : Type u} {W : Type v} (X : Topo.Complex V) (Y : Topo.Complex W) [ContractibleSpace X.Realization],
  ContractibleSpace (X.join Y).Realization

Topo.Complex.strongDeformationRetract_deletion :
{V : Type u} →
  (K : Topo.Complex V) →
    (S : Set V) →
      (h : K.IndependentVertices S) →
        (hc : ∀ (a : V) (_hSa : a ∈ S) (ha : {a} ∈ K.faces), ContractibleSpace (K.link a ha).Realization) →
          Topo.Complex.StrongDeformationRetract (Topo.Complex.deletion_subset K S)

Topo.Complex.theorem68 :
{V : Type u} →
  (K : Topo.Complex V) →
    (Sep : Set V) →
      (hsep : K.IndependentVertices Sep) →
        (hlink :
            (a : V) →
              (_hSa : a ∈ Sep) →
                (ha : {a} ∈ K.faces) → (K.link a ha).SimplicialEquiv (Topo.Farey.complex.join Topo.Farey.complex)) →
          Topo.Complex.StrongDeformationRetract (Topo.Complex.deletion_subset K Sep)

Topo.DiskArc.Chart.cone :
∀ {V : Type u} {Mark : Type v} {Face : Type w} {K : Topo.Complex V} {I : Topo.DiskArc.Incidence K Mark Face} {d : Face}
  (C : Topo.DiskArc.Chart I d) (hflag : K.IsFlagDisk), K.IsConeVertex C.apexVertex

Topo.Budget.coneHypothesis_of_disk_charts :
∀ {V : Type u} [inst : DecidableEq V] {A : Topo.Complex V} (loop : V → Prop) (ends : V → Finset Topo.Budget.Mark)
  (hflag : A.IsFlagDisk) (R : (s : Finset V) → Type u) [inst_1 : (s : Finset V) → Fintype (R s)]
  [inst_2 : (s : Finset V) → DecidableEq (R s)]
  (models : (s : Finset V) → Topo.Budget.Map (Topo.Budget.LocalEdge s) (R s))
  (model_loop : ∀ (s : Finset V) (e : Topo.Budget.LocalEdge s), (models s).Loop e ↔ loop ↑e)
  (model_ends : ∀ (s : Finset V) (e : Topo.Budget.LocalEdge s), (models s).ends e = ends ↑e)
  (planar :
    ∀ (s : Finset V), s.Nonempty → (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s → (models s).ObjectPlanarity)
  (legal : ∀ s ∈ A.faces, (models s).Legal)
  (incidence :
    (S : (Topo.BadFiltration.ofEndpoints A loop ends).GoodFace) →
      Topo.DiskArc.Incidence ((Topo.BadFiltration.ofEndpoints A loop ends).goodLink S) Topo.Budget.Mark (R ↑S))
  (charts :
    ∀ (S : (Topo.BadFiltration.ofEndpoints A loop ends).GoodFace) (d : R ↑S),
      (models ↑S).GoodFace ((models ↑S).faceAtoms d) →
        Nonempty (Topo.Budget.FaceChart loop ends S (models ↑S) (incidence S) d)),
  (Topo.BadFiltration.ofEndpoints A loop ends).ConeHypothesis

Topo.ClassicalInputs.tame_system :
∀ (h : Topo.ClassicalInputs.RelativeTameness) {E : Type} [inst : Fintype E] (G : Topo.ClassicalInputs.ArcSystem E),
  ∃ (G' : Topo.ClassicalInputs.ArcSystem E),
    (∀ (e : E), Topo.ClassicalInputs.OctahedralPL ↑(G'.arc e)) ∧
      ∀ (e : E), Topo.AmbientIsotopic Topo.MarkedSphere.marks ↑(G.arc e) ↑(G'.arc e)

Topo.ClassicalInputs.face_arcSystem :
∀ (s : Finset Topo.MarkedSphere.Vertex) (hs : Topo.MarkedSphere.IsFace s),
  ∃ (G : Topo.ClassicalInputs.ArcSystem ↥s),
    (∀ (e : ↥s), Topo.MarkedSphere.ArcClass.mk (G.arc e) = ↑↑e) ∧ ∀ (e : ↥s), Topo.MarkedSphere.Essential ↑(G.arc e)

Topo.ClassicalInputs.DiskInteriorEndpointIsotopy.global :
∀ (hC4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) {D Z Z' : Set ↑Topo.MarkedSphere.Space}
  (P : Topo.ClassicalInputs.DiskPatch D) (a : Topo.MarkedSphere.SegmentWitness Z)
  (b : Topo.MarkedSphere.SegmentWitness Z') (hfirst : a.first = b.first) (hlast : a.last = b.last)
  (hmarks : Topo.ClassicalInputs.TwoEndpointInteriorMarks D a.first a.last) (hZ : Z ⊆ interior D)
  (hZ' : Z' ⊆ interior D) (H : Topo.ClassicalInputs.SegmentHomotopy a b (interior D)),
  Topo.AmbientIsotopic Topo.MarkedSphere.marks Z Z'

Topo.RealRibbon.construct :
{E : Type} →
  [inst : Fintype E] →
    (c1 : Topo.ClassicalInputs.RelativeTameness) →
      (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
        (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
          (G : Topo.ClassicalInputs.ArcSystem E) → Topo.RealRibbon.Certificate G

Topo.RealRibbon.Certificate.model_structure :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G),
  (∀ (d : Topo.Budget.Dart E), C.model.origin (C.model.rotation d) = C.model.origin d) ∧
    (∀ (d d' : Topo.Budget.Dart E),
        C.model.origin d = C.model.origin d' → ∃ n < Fintype.card (Topo.Budget.Dart E), (C.model.rotation ^ n) d = d') ∧
      (∀ (d : Topo.Budget.Dart E), C.model.side (C.model.facePerm d) = C.model.side d) ∧
        (∀ (f : Fin C.faceCount), Fintype.card E = 0 ∨ ∃ (d : Topo.Budget.Dart E), C.model.side d = f) ∧
          Topo.Budget.Connected C.model.adj Finset.univ ∧
            ↑(C.model.used Finset.univ).card + ∑ f : Fin C.faceCount, (2 - ↑(C.model.boundaryCount f)) =
              ↑(Fintype.card E) + 2

Topo.RealRibbon.Certificate.fullDictionary :
{E : Type} →
  [inst : Fintype E] →
    {G : Topo.ClassicalInputs.ArcSystem E} →
      (C : Topo.RealRibbon.Certificate G) →
        C.complement.Regions Finset.univ ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G Finset.univ)ᶜ

Topo.RealRibbon.Certificate.emptyDictionary :
{E : Type} →
  [inst : Fintype E] →
    {G : Topo.ClassicalInputs.ArcSystem E} →
      (C : Topo.RealRibbon.Certificate G) →
        C.complement.Regions ∅ ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G ∅)ᶜ

Topo.RealRibbon.Certificate.dictionary_all_subsingleton :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G)
  [Subsingleton E] (Q : Finset E),
  ∃ (D : C.complement.Regions Q ≃ Topo.RealRibbon.Components (Topo.RealRibbon.retainedGraph G Q)ᶜ),
    ∀ (r : C.complement.Regions Q), ↑(D r) = C.realize ↑r

Topo.RealRibbon.Certificate.active_carriers_cover :
∀ {E : Type} [inst : Fintype E] {G : Topo.ClassicalInputs.ArcSystem E} (C : Topo.RealRibbon.Certificate G)
  (Q : Finset E),
  ⋃ a ∈ ↑(C.model.active Q), ⇑(C.motion.slice 1) ⁻¹' C.complement.atomCarrier a = (Topo.RealRibbon.retainedGraph G Q)ᶜ

Topo.AmbientIsotopy.extendByIdentity :
{X : Type u} →
  [inst : TopologicalSpace X] →
    {D B : Set X} → (hD : IsClosed D) → (H : Topo.AmbientIsotopy {x : ↑D | ↑x ∈ B ∪ frontier D}) → Topo.AmbientIsotopy B

Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_X :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings) →
                              Topo.Complex.StrongDeformationRetract
                                (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

Topo.ConditionalCurveContractibility.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (proposition61 : Topo.ConditionalCurveContractibility.Proposition61)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy)
  (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection) (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_Y0 :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings) →
                              Topo.Complex.StrongDeformationRetract
                                (Topo.BadFiltration.stage_subset Topo.MarkedSphere.badFiltration 0)

Topo.ConditionalCurveContractibility.real_nonempty_strongDeformationRetraction_X :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s))

Topo.ConditionalCurveContractibility.X_contractible_of_A :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization), ContractibleSpace Topo.MarkedSphere.X.Realization

Topo.ConditionalCurveContractibility.conditional_contractibility_chain :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (proposition61 : Topo.ConditionalCurveContractibility.Proposition61)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy)
  (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection) (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ConditionalCurveContractibility.real_budget_for_layer :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (p : ℕ) (S : Topo.MarkedSphere.badFiltration.LayerFace p),
  ∃ (D : Topo.ConditionalCurveContractibility.FaceData ↑↑S),
    D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧
        D.certificate.model.PureBad ∧
          ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge ↑↑S) (Fin D.certificate.faceCount))),
            D.certificate.model.GoodFace r

Topo.ConditionalCurveContractibility.real_coneHypothesis :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings), Topo.MarkedSphere.badFiltration.ConeHypothesis

Topo.ConditionalCurveContractibility.face_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : s ∈ Topo.MarkedSphere.A.faces), s.card ≤ 1920

Topo.ConditionalCurveContractibility.bad_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4l : Topo.ClassicalInputs.BasedLoopIsotopy) (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : s ∈ Topo.MarkedSphere.A.faces),
  (Topo.MarkedSphere.badFiltration.bv s).card ≤ 1920

Topo.CurveComplexMain.strongDeformationRetraction_X :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
        (c2b : Topo.ClassicalInputs.ArcNonseparation) →
          (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
            (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
              (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) →
                  (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c
                                (Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical
                                  { jordan := c2a, properArc := properArc,
                                    alexander := Topo.DiskAlexanderScaling.diskAlexander }))

Topo.CurveComplexMain.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveB : Topo.GenusTwoInputs.BigonCriterion) (curveE : Topo.GenusTwoInputs.ClosedCurveBaer)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.conditional_contractibility_chain_direct :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ClassicalCurveContractibility.proposition61_of_classical :
(hH : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists) →
  (hT : Topo.ClassicalInputs.RelativeTameness) →
    (hL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) →
      (hJ : Topo.GenusTwoSphereClassical.Jordan) →
        (hA : Topo.GenusTwoSphereClassical.ArcComplement) →
          (hBH : Topo.GenusTwoCoverInputs.BirmanHilden) →
            (hE : Topo.TwistClassical.EquivariantCollar) →
              (hTC : Topo.TwistClassical.TwistComparison) →
                (hHR : Topo.TwistClassical.HalfTwistRigidity) →
                  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) →
                    (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses) →
                      (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) →
                        (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates) →
                          Topo.ConditionalCurveContractibility.Proposition61

Topo.ClassicalCurveContractibility.actualVertexEquiv :
(C : Topo.GenusTwoCoverInputs.Cover) →
  (hL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) →
    (hJ : Topo.GenusTwoSphereClassical.Jordan) →
      (hA : Topo.GenusTwoSphereClassical.ArcComplement) →
        (hBH : Topo.GenusTwoCoverInputs.BirmanHilden) →
          (hE : Topo.TwistClassical.EquivariantCollar) →
            (hTC : Topo.TwistClassical.TwistComparison) →
              (hHR : Topo.TwistClassical.HalfTwistRigidity) →
                (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) →
                  (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses) →
                    Topo.MarkedSphere.X.FaceVertex ≃ Topo.GenusTwo.KPrime.FaceVertex

Topo.CurveComplexContractibility.genus_two_contractible_direct :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.real_strongDeformationRetraction_X :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

Topo.OpenEdgeFlatness.openEdgeLocalFlatness :
∀ (E : Type) [inst : Fintype E] (G : Topo.ClassicalInputs.ArcSystem E),
  (∀ (e : E), Topo.ClassicalInputs.OctahedralPL ↑(G.arc e)) → G.OpenEdgeLocalFlatness

Topo.TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid :
∀ (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration),
  Topo.ClassicalInputs.DiskInteriorEndpointIsotopy

Topo.TwoPointDiskTwist.halfTwistRigidity_of_square_power_schoenflies_braid :
∀ (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity), Topo.TwistClassical.HalfTwistRigidity

Topo.StandardSubsurfaceCurves.incompressibleIsotopy_of_bigon_annulus :
∀ (hM : Topo.GenusTwoInputs.PolygonRegularity) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hDS : Topo.StandardSubsurfaceCurves.DiskSchoenflies) (hB : Topo.GenusTwoInputs.BigonCriterion)
  (hE : Topo.GenusTwoInputs.ClosedCurveBaer) (hI : Topo.GenusTwoInputs.IncompressibleEssential)
  (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hGP : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (hIB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (hAC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (hDA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus) (hEB : Topo.StandardSubsurfaceCurves.InteriorCurveBaer)
  (hPC : Topo.StandardSubsurfaceCurves.ParallelCopy), Topo.GenusTwoInputs.IncompressibleIsotopy

Topo.StandardSubsurfaceCurves.subsurfaceIntersection_of_bigon :
∀ (hM : Topo.GenusTwoInputs.PolygonRegularity) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hDS : Topo.StandardSubsurfaceCurves.DiskSchoenflies) (hB : Topo.GenusTwoInputs.BigonCriterion)
  (hE : Topo.GenusTwoInputs.ClosedCurveBaer) (hI : Topo.GenusTwoInputs.IncompressibleEssential)
  (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hGP : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (hIB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion), Topo.GenusTwoInputs.SubsurfaceIntersection

Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.ClassicalCurveContractibility.conditional_contractibility_chain_of_classical :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4l : Topo.ClassicalInputs.BasedLoopIsotopy)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (fill : Topo.ConditionalCurveContractibility.SameBaseLoopFillings)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hHR : Topo.TwistClassical.HalfTwistRigidity) (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization)
  (curveG : Topo.GenusTwoInputs.GeneralPosition) (curveP : Topo.GenusTwoInputs.SeparatingParity)
  (curveC : Topo.GenusTwoInputs.SeparatingCut) (curveA : Topo.GenusTwoInputs.AnnulusIsotopy)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveL : Topo.GenusTwoInputs.IncompressibleIsotopy) (curveN : Topo.GenusTwoInputs.SubsurfaceIntersection)
  (curveS : Topo.GenusTwoInputs.TorusSlopes),
  ContractibleSpace Topo.MarkedSphere.X.Realization ∧
    ContractibleSpace Topo.GenusTwo.KPrime.Realization ∧ ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexContractibility.real_budget_for_layer :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (p : ℕ) (S : Topo.MarkedSphere.badFiltration.LayerFace p),
  ∃ (D : Topo.ConditionalCurveContractibility.FaceData ↑↑S),
    D.certificate.model.ObjectPlanarity ∧
      D.certificate.model.Legal ∧
        D.certificate.model.PureBad ∧
          ∃ (r : Finset (Topo.Budget.Atom (Topo.Budget.LocalEdge ↑↑S) (Fin D.certificate.faceCount))),
            D.certificate.model.GoodFace r

Topo.CurveComplexContractibility.real_coneHypothesis :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators),
  Topo.MarkedSphere.badFiltration.ConeHypothesis

Topo.CurveComplexContractibility.face_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (s : Finset Topo.MarkedSphere.Vertex)
  (hs : s ∈ Topo.MarkedSphere.A.faces), s.card ≤ 1920

Topo.CurveComplexContractibility.bad_card_le_1920 :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (s : Finset Topo.MarkedSphere.Vertex)
  (hs : s ∈ Topo.MarkedSphere.A.faces), (Topo.MarkedSphere.badFiltration.bv s).card ≤ 1920

Topo.CurveComplexContractibility.real_strongDeformationRetraction_Y0 :
(c1 : Topo.ClassicalInputs.RelativeTameness) →
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) →
    (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) →
      (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem) →
        (c2a : Topo.ClassicalInputs.JordanSchoenflies) →
          (c2b : Topo.ClassicalInputs.ArcNonseparation) →
            (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) →
              (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) →
                (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) →
                  (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy) →
                    (c5e : Topo.ClassicalInputs.DiskPointTransport) →
                      (c5g : Topo.ClassicalInputs.GraphGeneralPosition) →
                        (c5c : Topo.ClassicalInputs.BigonCriterion) →
                          (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators) →
                            Topo.Complex.StrongDeformationRetract
                              (Topo.BadFiltration.stage_subset Topo.MarkedSphere.badFiltration 0)

Topo.CurveComplexContractibility.real_nonempty_strongDeformationRetraction_X :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c1e : Topo.ClassicalInputs.OpenEdgeLocalFlatnessTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (c4d : Topo.ClassicalInputs.DiskInteriorEndpointIsotopy)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators),
  Nonempty (Topo.Complex.StrongDeformationRetract (Topo.ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s))

Topo.CurveComplexContractibility.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (curveS : Topo.GenusTwoInputs.TorusSlopes), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedSlopesH : Topo.CappedTorusBridge.ClosedTorusSlopesH), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CappedTorusBridge.torusSlopes_of_closedTorus :
(hJ : Topo.GenusTwoSphereClassical.Jordan) →
  (hT : Topo.GenusTwoInputs.TorusDichotomy) →
    (hE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) →
      (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation) →
        (hC : Topo.CappedTorusBridge.ClosedTorusCurveBaer) →
          (cl : Topo.CappedTorusBridge.ClosedTorusClassification) → Topo.GenusTwoInputs.TorusSlopes

Topo.CappedTorusBridge.torusSlopes_nonempty_of_closedTorus :
∀ (hJ : Topo.GenusTwoSphereClassical.Jordan) (hT : Topo.GenusTwoInputs.TorusDichotomy)
  (hE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hC : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (h : Topo.CappedTorusBridge.ClosedTorusSlopes),
  Nonempty Topo.GenusTwoInputs.TorusSlopes

Topo.CappedTorusBridge.closedEquiv :
(hJ : Topo.GenusTwoSphereClassical.Jordan) →
  (hT : Topo.GenusTwoInputs.TorusDichotomy) →
    (hE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) →
      (hC : Topo.CappedTorusBridge.ClosedTorusCurveBaer) →
        Topo.OneHoledTorus.Vertex ≃ Topo.SurfaceCurves.Class Topo.CappedTorusModel.StandardTorus

Topo.CappedTorusBridge.intersection_closed_eq :
∀ (hJ : Topo.GenusTwoSphereClassical.Jordan) (hT : Topo.GenusTwoInputs.TorusDichotomy)
  (hE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (hBP : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (hC : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (c d : Topo.SurfaceCurves.Curve Topo.OneHoledTorus.Space)
  (hc : Topo.OneHoledTorus.Proper c) (hd : Topo.OneHoledTorus.Proper d),
  Topo.SurfaceCurves.intersection (Topo.SurfaceCurves.classOf c) (Topo.SurfaceCurves.classOf d) =
    Topo.SurfaceCurves.intersection (Topo.SurfaceCurves.classOf (Topo.CappedTorusBridge.standardCurve hJ hT c hc))
      (Topo.SurfaceCurves.classOf (Topo.CappedTorusBridge.standardCurve hJ hT d hd))

Topo.CappedTorusBridge.exists_representative_avoiding_disk :
∀ (hJ : Topo.GenusTwoSphereClassical.Jordan) (a : Topo.SurfaceCurves.Class Topo.CappedTorusModel.StandardTorus),
  ∃ (v : Topo.SurfaceCurves.Curve Topo.CappedTorusModel.StandardTorus),
    Topo.SurfaceCurves.classOf v = a ∧
      Disjoint (↑v) Topo.CappedTorusBridge.fillingDisk ∧
        ↑v ⊆ Topo.CappedTorusModel.CappedPolygon.standardInclude '' Topo.OneHoledTorus.inside

Topo.CappedTorusBridge.closedTorusCurveBaer_of_H :
∀ (cl : Topo.CappedTorusBridge.ClosedTorusClassificationH), Topo.CappedTorusBridge.ClosedTorusCurveBaer

Topo.CappedTorusBridge.closedTorusSlopes_of_H :
∀ (h : Topo.CappedTorusBridge.ClosedTorusSlopesH), Topo.CappedTorusBridge.ClosedTorusSlopes

Topo.CappedTorusModel.CappedPolygon.standardHomeomorph :
Topo.CappedTorusModel.CappedPolygon.Space ≃ₜ Topo.CappedTorusModel.StandardTorus

Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (c5s : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical :
∀ (h : Topo.PLBigonSurgery.ClassicalSurgeryInputs), Topo.ClassicalInputs.BigonSurgeryWithSpectators

Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs :
∀ (ht : Topo.ClassicalInputs.RelativeTameness) (hg : Topo.ClassicalInputs.GraphGeneralPosition)
  (ci : Topo.ClassicalInputs.InteriorEndpointIsotopy) (cl : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hc : Topo.ClassicalInputs.BigonCriterion) (hs : Topo.ClassicalInputs.BigonSurgeryWithSpectators)
  (hSide : Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide)
  (hLoop : Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush)
  (hNonloop : Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush),
  ContractibleSpace Topo.MarkedSphere.A.Realization

Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved :
∀ (hJ : Topo.ClassicalInputs.JordanSchoenflies) (hS : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hA : Topo.PLBigonSurgery.DiskAlexander), Topo.MarkedSphere.SurgerySpecifications.LoopCrossingPush

Topo.MarkedSphere.SurgerySpecifications.nonloopcrossingpush_proved :
∀ (hJ : Topo.ClassicalInputs.JordanSchoenflies) (hPS : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hA : Topo.PLBigonSurgery.DiskAlexander), Topo.MarkedSphere.SurgerySpecifications.NonloopCrossingPush

Topo.MarkedSphere.JointMinimalPosition.joint_minimal_representatives :
∀ (ht : Topo.ClassicalInputs.RelativeTameness) (hg : Topo.ClassicalInputs.GraphGeneralPosition)
  (ci : Topo.ClassicalInputs.InteriorEndpointIsotopy) (cl : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition) (β : Topo.MarkedSphere.EssentialArc)
  (s : Finset Topo.MarkedSphere.Vertex), Nonempty (Topo.MarkedSphere.JointMinimalPosition.JointMinimalFamily ht hg β s)

Topo.CurveComplexMain.hatcher_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition),
  ContractibleSpace Topo.MarkedSphere.A.Realization

Topo.MarkedSphere.SurgerySpecifications.nonloopdiskside_proved :
∀ (hT : Topo.ClassicalInputs.RelativeTameness) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hN : Topo.ClassicalInputs.ArcNonseparation) (hPS : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hA : Topo.PLBigonSurgery.DiskAlexander), Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide

Topo.MarkedSphere.ArcSurgerySideTaskMatching.wholeIntervalMatching_proved :
∀ (ht : Topo.ClassicalInputs.RelativeTameness) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hS : Topo.PLBigonSurgery.ProperDiskArcSchoenflies) (hA : Topo.PLBigonSurgery.DiskAlexander),
  Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching

Topo.MarkedSphere.ArcSurgerySideSplit.initialCrossingPrefix_proved :
∀ (ht : Topo.ClassicalInputs.RelativeTameness) (hJ : Topo.ClassicalInputs.JordanSchoenflies)
  (hS : Topo.PLBigonSurgery.ProperDiskArcSchoenflies) (hA : Topo.PLBigonSurgery.DiskAlexander),
  Topo.MarkedSphere.ArcSurgerySideSplit.InitialCrossingPrefix

Topo.MarkedSphere.ArcSurgerySideSplit.oldArcBoundary_proved :
∀ (ht : Topo.ClassicalInputs.RelativeTameness) (hA : Topo.ClassicalInputs.ArcNonseparation)
  (hJ : Topo.ClassicalInputs.JordanSchoenflies), Topo.MarkedSphere.ArcSurgerySideSplit.OldArcBoundary

Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (alexander : Topo.PLBigonSurgery.DiskAlexander) (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
  (hHatcher : ContractibleSpace Topo.MarkedSphere.A.Realization) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexClassical.hatcher_contractible_of_disk_side :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (alexander : Topo.PLBigonSurgery.DiskAlexander)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (hSide : Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide), ContractibleSpace Topo.MarkedSphere.A.Realization

Topo.CurveComplexClassical.genus_two_contractible_of_disk_side :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (alexander : Topo.PLBigonSurgery.DiskAlexander)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes)
  (hSide : Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide), ContractibleSpace Topo.GenusTwo.K.Realization

Topo.CurveComplexClassical.genus_two_contractible :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy)
  (hS : Topo.TwoPointDiskTwist.DiskArcStraightening) (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration)
  (c5e : Topo.ClassicalInputs.DiskPointTransport) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (alexander : Topo.PLBigonSurgery.DiskAlexander)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists)
  (hHL : Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveA : Topo.GenusTwoInputs.AnnulusIsotopy) (curveT : Topo.GenusTwoInputs.TorusDichotomy)
  (curveI : Topo.GenusTwoInputs.IncompressibleEssential) (curveB : Topo.GenusTwoInputs.BigonCriterion)
  (curveE : Topo.GenusTwoInputs.ClosedCurveBaer) (diskJ : Topo.StandardSubsurfaceCurves.DiskSchoenflies)
  (boundary : Topo.StandardSubsurfaceCurves.BoundaryPreservation)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes),
  ContractibleSpace Topo.GenusTwo.K.Realization

Topo.DiskAlexanderScaling.diskAlexander :
∀ (h : ↑Topo.MarkedSphere.ClosedDisc ≃ₜ ↑Topo.MarkedSphere.ClosedDisc),
  (∀ z ∈ Topo.ClassicalInputs.discBoundary, h z = z) →
    ∃ (H : Topo.AmbientIsotopy Topo.ClassicalInputs.discBoundary), H.slice 1 = h

Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting :
∀ (C : Topo.GenusTwoCoverInputs.Cover) (Y : Type) [inst : TopologicalSpace Y]
  (H : C(↑unitInterval × Y, Topo.GenusTwoCoverInputs.PuncturedSphere)) (f : C(Y, C.UnbranchedTotal)),
  (∀ (y : Y), C.unbranchedProjection (f y) = H (0, y)) →
    ∃! F : C(↑unitInterval × Y, C.UnbranchedTotal),
      (∀ (y : Y), F (0, y) = f y) ∧ ∀ (t : ↑unitInterval) (y : Y), C.unbranchedProjection (F (t, y)) = H (t, y)

Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer :
∀ (curveE : Topo.GenusTwoInputs.ClosedCurveBaer), Topo.GenusTwoInputs.AnnulusIsotopy

Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan :
∀ (c2a : Topo.ClassicalInputs.JordanSchoenflies), Topo.StandardSubsurfaceCurves.DiskSchoenflies

Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan :
∀ (c2a : Topo.ClassicalInputs.JordanSchoenflies), Topo.StandardSubsurfaceCurves.BoundaryPreservation

Topo.GenusTwo.AnalyticTransitions.spaceAnalyticManifold :
IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ Topo.GenusTwo.Space

Topo.GenusTwo.AnalyticTransitions.conformalAtlas_transition_real_det_pos :
∀ (e f : OpenPartialHomeomorph Topo.GenusTwo.Space ℂ) (he : e ∈ Topo.GenusTwo.HolomorphicCoordinates.conformalAtlas)
  (hf : f ∈ Topo.GenusTwo.HolomorphicCoordinates.conformalAtlas) {w : ℂ} (hw : w ∈ (e.symm.trans f).source),
  0 < (fderiv ℝ (↑(e.symm.trans f)) w).det

Topo.GenusTwo.CWCertification.spaceCWComplex :
Topology.CWComplex Set.univ

Topo.GenusTwo.CWCertification.standardCW_cell_counts :
Nat.card (Topology.CWComplex.cell Set.univ 0) = 1 ∧
  Nat.card (Topology.CWComplex.cell Set.univ 1) = 4 ∧ Nat.card (Topology.CWComplex.cell Set.univ 2) = 1

Topo.GenusTwo.OctagonCells.finiteCellDecomposition :
Topo.GenusTwo.OctagonCells.FiniteCellCertificate

Topo.GenusTwo.OctagonCells.eulerCharacteristic_eq :
Topo.GenusTwo.OctagonCells.eulerCharacteristic = -2

Topo.ArcFaceSharpBound.face_card_le_twelve :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : s ∈ Topo.MarkedSphere.A.faces), s.card ≤ 12

Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit),
  (∀ s ∈ Topo.MarkedSphere.A.faces, s.card ≤ 12) ∧ ∃ s ∈ Topo.MarkedSphere.A.faces, s.card = 12

Topo.ArcComplexDimension.X_maximum_face_size :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies),
  (∀ s ∈ Topo.MarkedSphere.X.faces, s.card ≤ 12) ∧ ∃ s ∈ Topo.MarkedSphere.X.faces, s.card = 12

Topo.ArcComplexDimension.maximal_iff_triangulation :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy)
  (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (s : Finset Topo.MarkedSphere.Vertex),
  Topo.SimpleSphereTriangulationFaces.MaximalFace s ↔ Topo.SimpleSphereTriangulationFaces.TriangulationFace s

Topo.ArcComplexDimension.maximal_face_card_eq_twelve :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c2b : Topo.ClassicalInputs.ArcNonseparation) (c5g : Topo.ClassicalInputs.GraphGeneralPosition)
  (c5c : Topo.ClassicalInputs.BigonCriterion) (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (s : Finset Topo.MarkedSphere.Vertex) (hs : Topo.SimpleSphereTriangulationFaces.MaximalFace s), s.card = 12

Topo.CurveComplexMain.genus_two_contractible_of_homeomorph :
∀ {X : Type u_1} [inst : TopologicalSpace X] (h : X ≃ₜ Topo.GenusTwo.Space) (c1 : Topo.ClassicalInputs.RelativeTameness)
  (c1r : Topo.ClassicalInputs.PLRegularNeighborhood) (c3 : Topo.ClassicalInputs.PlanarComplementTheorem)
  (c2a : Topo.ClassicalInputs.JordanSchoenflies) (c2b : Topo.ClassicalInputs.ArcNonseparation)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit)
  (c4m : Topo.ClassicalInputs.MixedEndpointIsotopy) (hS : Topo.TwoPointDiskTwist.DiskArcStraightening)
  (hB : Topo.TwoPointDiskTwist.TwoStrandBraidGeneration) (c5e : Topo.ClassicalInputs.DiskPointTransport)
  (c5g : Topo.ClassicalInputs.GraphGeneralPosition) (c5c : Topo.ClassicalInputs.BigonCriterion)
  (properArc : Topo.PLBigonSurgery.ProperDiskArcSchoenflies)
  (hm : Topo.MarkedSphere.JointMinimalPosition.FiniteSimultaneousMinimalPosition)
  (hHcone : Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists) (hMC : Topo.GenusTwoCoverInputs.SymmetricMappingClasses)
  (hCC : Topo.GenusTwoCoverInputs.ChangeCoordinates) (hBH : Topo.GenusTwoCoverInputs.BirmanHilden)
  (hDCC : Topo.LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : Topo.LiftReverseAdjacency.CrossingPairCoordinates)
  (hE : Topo.TwistClassical.EquivariantCollar) (hTC : Topo.TwistClassical.TwistComparison)
  (hSquare : Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm)
  (hPower : Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity) (curveG : Topo.GenusTwoInputs.GeneralPosition)
  (curveP : Topo.GenusTwoInputs.SeparatingParity) (curveC : Topo.GenusTwoInputs.SeparatingCut)
  (curveT : Topo.GenusTwoInputs.TorusDichotomy) (curveI : Topo.GenusTwoInputs.IncompressibleEssential)
  (curveB : Topo.GenusTwoInputs.BigonCriterion) (curveE : Topo.GenusTwoInputs.ClosedCurveBaer)
  (interiorG : Topo.StandardSubsurfaceCurves.InteriorGeneralPosition)
  (interiorB : Topo.StandardSubsurfaceCurves.InteriorBigonCriterion)
  (annulusC : Topo.StandardSubsurfaceCurves.AnnulusCircleClassification)
  (disjointA : Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
  (interiorE : Topo.StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : Topo.StandardSubsurfaceCurves.ParallelCopy)
  (closedBaer : Topo.CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : Topo.CappedTorusBridge.ClosedTorusSlopes),
  ContractibleSpace (Topo.SurfaceCurves.C1 X).Realization

Topo.ArcFaceSharpBound.stage_twelve_eq_arcComplex :
∀ (c1 : Topo.ClassicalInputs.RelativeTameness) (c1r : Topo.ClassicalInputs.PLRegularNeighborhood)
  (c3 : Topo.ClassicalInputs.PlanarComplementTheorem) (c2a : Topo.ClassicalInputs.JordanSchoenflies)
  (c4i : Topo.ClassicalInputs.InteriorEndpointIsotopy) (c4ls : Topo.ClassicalInputs.BasedLoopIsotopySplit),
  Topo.MarkedSphere.badFiltration.stage 12 = Topo.MarkedSphere.A
```

<!-- END MACHINE-CHECKED TYPES -->

## Build and verification

Requirements: elan, the toolchain in `lean-toolchain`
(`leanprover/lean4:v4.35.0-rc3`), Mathlib `v4.35.0-rc3` with dependency revisions
locked by `lake-manifest.json`, and Python 3.9 or newer. On a new machine,
install elan and prepare the pinned toolchain/packages first. Initial setup
may require network access:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake exe cache get
```

With the locked dependencies and toolchain present, checking is offline:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake --no-cache build
python3 verification/verify.py
```

The verifier uses Python's standard library and Lake/Lean, without a downloader,
Git commands or secret-file reads. It checks frozen statement/specification
and configuration hashes; Mathlib-only imports; all public Lean sources for
forbidden shortcuts and kernel-check overrides; default-build coverage;
portable source paths; the full default build; README machine types; complete main and sphere type prints;
parameter definitions; and actual `#print axioms` for **104 key declarations**. It also checks every project declaration, including private/generated constants,
for axiom dependencies, declaration kind, unsafe flags and implementation attributes,
and independently replays all project declarations in a fresh trust-zero kernel environment,
and runs disposable-copy negative regressions, including diagnostic interpolation across
line breaks and intervening comments. Brace expressions in all string literals receive
conservative forbidden-item checks, independent of prefixes or macro context.
All local independence scans use Topo.DependencyAudit.reachable to expand types, values, all mutual inductive members, and every constructor field. Proof-value checks start from the proof's referenced constants, then use the same complete closure. The final parameter gates recursively expand parameter domains; kernel-checked memory regressions must reject hidden
curve-classification premises, work specifications hidden in structure fields or parameter domains, and side sub-specifications, with benign controls. Every Lean source, printer and verifier/configuration file is frozen. It
records every exported project signature and writes
`verification/results/summary.json`. Failure exits nonzero. Historical module
audits are imported by the default target as well.

For a clean project build, remove only generated `.lake/build` before checking;
retain installed dependencies. Release acceptance also uses a separate
source-only copy without a project build cache. Package symlinks are local
environment conveniences; no package location is embedded in sources.
CI prepares dependencies online, then runs the same verifier and uploads results.

## File map

| Files | Purpose |
| --- | --- |
| `Statements.lean`, `Topo/StatementVerification.lean` | Mathlib-only statements and exact checking proofs |
| `Topo/Basic.lean`, `WeakRealization.lean`, `StrongDeformation.lean`, `BlockGluing.lean`, `CompactSubcomplex.lean`, `FiniteNullContractible.lean` | Infinite weak realization and topology core |
| `Topo/BadFiltration.lean`, `StratifiedRetraction.lean`, `StratifiedContraction.lean` | Bad-face filtration and finite-stage relative contraction |
| `Topo/Budget*.lean`, `RibbonBudget.lean`, `Disk*.lean`, `PuncturedDiskClassification.lean` | Ribbon Budget, standard local path models and chart interfaces |
| `Topo/MarkedSphere.lean`, `Sphere*.lean`, `SixMarkedSphereArcs.lean` | Actual sphere, essential arc classes and A/X |
| `Topo/ClassicalInputs.lean`, `OpenEdgeLocalFlatness.lean`, `ArcCrossingControl.lean` | Corrected/strengthened classical specifications |
| `Topo/RealRibbon.lean`, `Ribbon*.lean`, `OpenEdgeDictionary.lean`, `RealRibbonObjects.lean`, `RealRibbonLegality.lean` | Real certificates, all-Q dictionaries, planarity and conditional Legal |
| `Topo/WeakJordanChart.lean`, `Jordan*.lean`, `OneMarkedJordanDisk.lean`, `TwoMarkedJordanDisk.lean` | Genuine global-valued weak Jordan charts |
| `Topo/RealArcFlagness.lean`, `ArcFiniteRealization.lean`, `SphereArcRealization.lean` | Finite/relative realization, flagness and zero-stage equality |
| `Topo/RealArcBudget.lean`, `RealArcCone.lean`, `ArcComplexUniformBound.lean`, `CurveContractibilityAssembly.lean`, `ClassicalCurveContractibilityAssembly.lean` | Superseded intermediate Budget/Cone and 26-/35-parameter assemblies |
| `Topo/TamedOpenEdgeTransport.lean`, `LegalArcBudget.lean`, `LegalArcCone.lean`, `LegalArcUniformBound.lean`, `LegalArcRetraction.lean`, `CurveComplexContractibilityAssembly.lean` | Legal-based Budget/Cone, bound 1920, direct 14-input retraction and retained 34-input direct theorem |
| `Topo/CurveComplexMain.lean` | New 40-input main, 9-input A contractibility, 14-input sphere retraction and supplied-homeomorphism transport |
| `Topo/CurveComplexClassical.lean`, `CurveComplexClassicalAssembly.lean` | Retained 45-input intermediate assembly, with five former inputs explicit |
| `Topo/CurveComplexTextbookAssembly.lean` | Retained preparation 45-input theorem with explicit Hatcher premise; 15-input sphere retraction |
| `Topo/PLBigonSurgery*.lean` | Reviewed classical disk statements and complete spectator-preserving surgery |
| `Topo/FiniteSurgeryChain*.lean`, `JointMinimalPosition*.lean` | Finite descent and proved joint minimal representatives |
| `Topo/HatcherSurgery*.lean`, `ArcSurgery*.lean`, `SurgerySpecifications*.lean`, `LoopCrossingPush*.lean`, `NonloopCrossingPush*.lean` | Hatcher surgery with specifications A/B/C proved internally |
| `Topo/CappedTorusBridgeAssembly.lean`, `CappedTorusBridgeSingle.lean` | Retained 44-input closed-torus theorem, alternative 43-input interface, and derived S |
| `Topo/CappedTorus*.lean` | Capped standard-torus model; essentiality, class and intersection bridges |
| `Topo/CurveComplexContractibilityStandard.lean` | Retained 43-input intermediate theorem with explicit S; standard 14-input sphere retraction |
| `Topo/TwoPoint*.lean`, `MarkedMappingClasses.lean`, `StandardTwistInputs.lean`, `HalfTwist*.lean` | Two-point disk geometry, C4d and HR derivations |
| `Topo/Subsurface*.lean`, `StandardSubsurface*.lean` | Standard surface inputs, L and N derivations |
| `Topo/OpenEdgeCentralChart.lean`, `OpenEdgeArcParameters.lean`, `OpenEdgeTwoRays.lean`, `OpenEdgeSectors.lean`, `OpenEdgeLocalFlatnessProof.lean`, `OpenEdgeFlatness*.lean` | Zero-premise C1e proof and retained open-edge assembly |
| `Topo/GenusTwo*.lean`, `Polygon*.lean`, `Separating*.lean`, `OneHoledTorusFarey.lean` | Fixed surface, regularity, curve inputs and link/deletion geometry |
| `Topo/Farey*.lean`, `Join.lean`, `IndependentDeletion.lean`, `DeletionPushout.lean` | Farey, joins and independent deletion |
| `Topo/*Audit.lean`, `ReleaseTypes.lean`, `ReleaseAudit.lean`, `Topo.lean` | Default-build audits, machine types and complete entry point |
| `docs/`, `verification/`, `.github/workflows/ci.yml` | Documentation, reproducible verifier and CI |

Historical task reports, logs, disposable scripts and packaging records are
outside the public source tree. Every proof/example/audit library module is
reachable from `Topo.lean`.

## Axioms, license and AI assistance

The kernel-axiom whitelist is `propext`, `Classical.choice`, `Quot.sound`.
No project `axiom`, `sorry`, `admit`, unsafe implementation or native decision
shortcut is permitted. Ordinary classical parameters remain mathematical
premises; the whitelist does not prove their truth or joint satisfiability.

Released under [Apache License 2.0](LICENSE). Dependencies retain their licenses.

The code was written by GPT models in **OpenAI Codex**, under human guidance.
**Anthropic Claude** provided planning and independent review. The work has
**not been certified by human experts**. Compilation, specification reviews
and axiom audits apply within the explicit conditional scope above.


## Five independent inputs discharged in this release

| Former input | Actual deriving theorem | Retained premises |
| --- | --- | --- |
| DiskAlexander | `Topo.DiskAlexanderScaling.diskAlexander` | None; unconditional Lean proof. |
| UnbranchedHomotopyLifting | `Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting` | None; unconditional Lean proof. |
| AnnulusIsotopy | `Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer` | Retained curveE : GenusTwoInputs.ClosedCurveBaer only. |
| DiskSchoenflies | `Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan` | Retained c2a : JordanSchoenflies only. |
| BoundaryPreservation | `Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan` | Retained c2a : JordanSchoenflies only. |

The last three rows are conditional consequences of retained classical inputs, not unconditional proofs of those textbook statements. The first two rows are unconditional project theorems.

