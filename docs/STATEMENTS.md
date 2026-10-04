# Independent statements and their premises

`Statements.lean` imports only Mathlib. Its SHA-256 digest is frozen in
`verification/statements.sha256.json`, which also freezes the corrected and
strengthened classical specifications and the release configuration. `Topo/StatementVerification.lean` derives
each statement from the library. Changing a statement requires an explicit new
digest and review; the verifier never updates the digest automatically.

The independent `Complex` includes the empty face and is downward closed. Its
realization consists of finite nonnegative barycentric weights summing to one.
The topology is the final topology of the inclusions of all finite closed
simplices, rather than a topology inherited from an infinite coordinate space.
The checking file translates an independent complex to `Topo.Complex` with
identical face sets; its realization and topology agree definitionally. All
statements refer to Mathlib's actual `ContractibleSpace` and path homotopy.

| Statement | Premises, one by one | Reference and verified conclusion |
| --- | --- | --- |
| `IndependentDeletion` | An arbitrary downward-closed complex; a specified subset S of vertices; distinct members of S span no edge; the ordinary link of every actual singleton vertex in S has contractible weak realization | §6.2, Corollary 6.5 and Theorem 6.8's deletion argument. The output is a jointly continuous homotopy of the whole realization, starting at identity, ending in the full deletion, and fixing the deletion throughout. Independence corresponds to Lemma 6.4; link contractibility comes from Lemma 6.6. Their real geometric derivations are now proved conditionally, now with L and N derived from the listed standard surface inputs. |
| `JoinContractible` | Two arbitrary complexes, on independent vertex types; the first realization is contractible | The join step used after Lemma 6.6. The join is contractible, including when the second complex has no actual vertices. There is no finiteness or local-finiteness premise. |
| `FareyContractible` | No external mathematical premise. Vertices are normalized primitive integral vectors: there is a vector of determinant one, the second coordinate is nonnegative, and at zero second coordinate the first is one. Edges have absolute determinant one. | The Farey factor appearing in §6.2. The entire weak realization is contractible. Finite height stages, arithmetic parent links, independent deletion and the directed-union theorem prove this without Whitehead. |
| `PuncturedDiskClassification` | The actual space `{z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}`; endpoints 1 and 1/4; ordinary homotopy relative to these endpoints | Standard local winding classification supporting the two-marked-disc spoke model in §10. The explicit family `exp(2πni profile(radius(t))) radius(t)` induces a bijection from ℤ onto the path classes, giving existence and uniqueness of the integer normal form, rather than only an unspecified cardinality equivalence. It does not identify these path classes with arbitrary ambient-isotopy classes of sphere arcs. |
| `RibbonBudget` | Finite edge and face-label types, a nonempty edge type, endpoint labels in `Fin 6`, dart rotation, dart-side labels and unused-mark locations; `ObjectPlanarity.separates`; `ObjectPlanarity.boundary_shape`; loop essentiality; empty mixed-bigon exclusion (`DistinctArcs`); every edge is a loop or has a distinct nonloop edge with the same endpoint pair (`PureBad`) | §9, Lemma 9.15. The conclusion is a full retained-graph incidence component, also a free gap, clean at its boundary, containing one or two interior marks. No good face, free gap, cone vertex, Budget conclusion or contraction is an input. Euler, global connectedness and the entire `Spherical` package are not premises. |

The frozen file also contains the finite ribbon incidence definitions used by the
proof modules. These definitions were relocated unchanged from `BudgetRegions`
and `BudgetModel`; they do not import a project proof. Atoms are tagged marks,
edges and whole complementary regions. A region is a nonempty connected set of
active atoms closed under adjacency. Retaining Q removes its edge atoms and
endpoint-mark atoms. Boundary edges are read from the dart-side labels. A region
label is not a boundary-walk orbit: a complementary region may have several
boundary circles. `GoodFace` appears only in the Budget conclusion.

The abstract stratified construction is separately exposed and its complete
parameter type is checked in the README machine block. It assumes
`ConeHypothesis` and a finite bound on bad-vertex counts. The real main proof
constructs these witnesses from 14 sphere classical inputs, with Alexander proved internally. The retained retraction uses its coarse 1920 bound; the release also proves the sharp bound 12 and dimension 11 independently. The
independent deletion statement above uses contractible links, with no cone
vertex premise, and supplies the independent strong-retraction audit in §6.2.

## Release assembly boundary

The independent statement file is unchanged from the previous release and
imports only Mathlib. The default target includes every retained library
module and all release audits. Four superseded draft modules are archived
outside the public tree. The canonical `retainedGraph_eq_arcs` theorem now
lives beside `retainedGraph` in `Topo/RealRibbon.lean`; its moved proof is
unchanged and all users import that single declaration.

<!-- BEGIN MAIN THEOREM STATEMENT NOTE -->
The current main is `Topo.CurveComplexMain.genus_two_contractible` with 40 explicit classical inputs. The former 45-input classical theorem remains a retained intermediate interface. Five independent inputs are discharged as recorded in DEPENDENCIES; no Hatcher or work specification is a main input. The five frozen independent statements remain unchanged.
<!-- END MAIN THEOREM STATEMENT NOTE -->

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


## Five independent inputs discharged in this release

| Former input | Actual deriving theorem | Retained premises |
| --- | --- | --- |
| DiskAlexander | `Topo.DiskAlexanderScaling.diskAlexander` | None; unconditional Lean proof. |
| UnbranchedHomotopyLifting | `Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting` | None; unconditional Lean proof. |
| AnnulusIsotopy | `Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer` | Retained curveE : GenusTwoInputs.ClosedCurveBaer only. |
| DiskSchoenflies | `Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan` | Retained c2a : JordanSchoenflies only. |
| BoundaryPreservation | `Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan` | Retained c2a : JordanSchoenflies only. |

The last three rows are conditional consequences of retained classical inputs, not unconditional proofs of those textbook statements. The first two rows are unconditional project theorems.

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
