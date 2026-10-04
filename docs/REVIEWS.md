# Model review summaries

These entries summarize existing reviews of exact Lean specifications and
fixed mathematical models. **Independent model review** means a separate
model review, not human expert certification. **Self-review** is identified
separately. Mathematical truth judgments do not construct Lean instances,
prove that the full parameter bundle is satisfiable, or certify the complete
paper. This packaging update performs no new independent mathematical review.
Historical findings are distinguished from changes subsequently proved in
the current release.

<a id="sphere-inputs"></a>
## Original sphere specifications — independent model review

Object: the original sphere classical-input bundle. The original planar
complement, ordinary interior-endpoint isotopy and unrestricted disk
interior-endpoint isotopy specifications were **judged false**. Band-direction
inconsistency and loss of endpoint braid information supplied the
counterexamples; the original whole bundle was therefore unsatisfiable.
The other fourteen specifications were judged mathematically true, with
precise source conversions still needed. In particular, ordinary path-class
uniqueness alone does not imply marked ambient-isotopy uniqueness. The
rejected specifications are not retained as compatibility aliases.

<a id="corrected-inputs"></a>
## Corrected planar complement and endpoint isotopy — independent model review

Object: per-band side choices, proper interior-endpoint homotopy, and the
disk specification with exactly two interior marks. The corrected versions
were **judged true**, with no newly confirmed false premise or hidden Budget,
Cone or contraction conclusion. Reservations: certificate-level classical
derivations, the general multi-mark cutting-spoke/point-pushing argument,
and precise source-to-model bridges. Historical dictionary and disk-isotopy
construction gaps were later addressed conditionally by project proofs;
this does not construct the remaining classical instances.

<a id="open-edge"></a>
## Open-edge local flatness — independent model review

Object: the exact unlabelled two-sided local normal form for an open edge of
a finite PL graph. It was judged mathematically true; no dictionary, Legal
or Budget conclusion was found in the specification. At review time, chart
existence was still a premise, and the flank fields were weaker than a full
disjoint open-side chart. **Current status:**
`Topo.OpenEdgeFlatness.openEdgeLocalFlatness` now proves the specification
without premises; the old review itself did not provide that proof.

<a id="based-loops"></a>
## Split based-loop interface — independent model review

Object: the `zero_disk` and `nonzero_isotopy` fields of
`BasedLoopIsotopySplit`. Both were judged true. Epstein's null/nonnull
arguments, topological parameterization and a common compact-support
extension support the route. The split does not derive the old full
null-class isotopy interface; the older unoriented-image specification was
also reviewed true. Splitting was a proof-route change, not correction of a
previously rejected old based-loop specification.

<a id="curve-inputs"></a>
## Closed-curve and cover specifications — independent model review

Object: eighteen fixed-model curve and covering specifications. No false
specification or disguised target theorem was confirmed; the specifications
were judged true in classical mathematics. `GenusTwoInputs.BigonCriterion`
was judged true for finite transverse circles, subject to innermost empty
bigon extraction and topological conversion. `ClosedCurveBaer` was judged
true for unoriented essential-circle images, subject to tameness and ambient
extension. Other reservations included peripheral exceptions, compact-boundary
slope classification, boundary motion, cover descent and model certification.
The review's old L/N and Proposition 6.1 construction gaps have since been
addressed conditionally in the project. S has now also been derived from
closed-torus statements by the proved capping/class/intersection bridge below.
The fixed model now has analytic/orientation and finite-CW certification; general surface classification and the remaining classical Lean instances remain external. The final release proves A contractible internally; it no longer needs an external Hatcher applicability bridge.

<a id="compatible-cover"></a>
## Compatible branched-cover charts — independent model review

Object: one common branched cover with square charts compatible with the
fixed lower cone coordinates. The specification was judged true and did not
encode selected arcs, a dictionary or intersection minima. At review time,
only a conditional forward intersection bound was available. Reservations:
construct the exact cover witness and its compatible charts; the same cover
must supply all local data. The current dictionary assembly is a later
conditional project result, not an instance supplied by this review.

<a id="pair-coordinates"></a>
## Disjoint and once-crossing pair coordinates — independent model review

Object: common coordinates for ordered nonseparating-circle pairs.
Both specifications were judged true. Distinct isotopy classes exclude
parallel circles in the disjoint case; finite transverse intersection exactly
one is essential in the crossing case. Reservations: topological tameness,
labelled boundary extension, cutting/gluing and orientation/genus certification.
The four-holed sphere is the compact cut surface, not the closure of an
open complement in the original surface. Historical assembly gaps were
subsequently addressed conditionally; no unconditional instance is supplied.

<a id="twist-self-review"></a>
## Twist specifications — self-review only

Object: `EquivariantCollar`, `TwistComparison` and `HalfTwistRigidity`.
The originating self-review judged them true and recorded them as explicit
parameters. **This entry is only self-review**, not independent review.
Its mark-exchange/nonidentity sanity check did not establish a unit half-twist
factor: odd higher powers would satisfy those two tests. The independent
review below corrects that evidence boundary.

<a id="twist-inputs"></a>
## Twist specifications — independent model review

Object: the same three exact twist specifications. All were judged true as
literally stated, with no counterexample or hidden parameter found.
`HalfTwistRigidity` carries the arc-recovery content of paper Lemma 4.10(ii)
in the retained direct interface. `EquivariantCollar` has no directly matching
quoted theorem; it uses a standard quotient-disk/annulus construction.
`TwistComparison` includes nonorientable surfaces and needs a local annulus
argument beyond the book's orientable version. Epstein's boundary-endpoint
theorem does not directly replace two-interior-endpoint recovery. The older
sanity check does not prove the unit factor. **Current status:** HR is derived
from four standard disk/twist inputs, whose separate review is below.

<a id="historical-chain"></a>
## Earlier conditional contractibility chain — independent model review

Object: the earlier 26-input assembly and its packaging. The explicit
conditional chain passed; an unconditional proof of the paper did not.
At that time loop filling, Proposition 6.1, Hatcher and classical instances
were premises. Duplicate declaration ownership and unbuilt superseded drafts
were also identified. The current release uses one canonical declaration,
archives the four drafts outside the public tree, constructs Proposition 6.1
conditionally and removes loop filling from the main chain. The final release also derives Hatcher contractibility internally; classical-instance limitations remain; earlier findings are not silently
treated as new instance proofs.

<a id="spectator-surgery"></a>
## Spectator-controlled surgery — transmitted review evidence

Object: `BigonSurgeryWithSpectators`. The earlier dependency ledger records
an independent mathematical judgment of truth and no hidden simultaneous
realization conclusion. **The retained source here is that earlier ledger,
not a separate primary review report.** Controlled spectator intersections
remain substantive geometric content. At the time of that review, local
surgery existence was an input; finite descent, termination and the original
conditional zero-intersection realization were proved downstream. In the
current release, `Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical`
derives C5s from JordanSchoenflies, ProperDiskArcSchoenflies and DiskAlexander;
see [the current classical disk-surgery review](#disk-surgery).

<a id="standard-subsurfaces"></a>
## Eight standard subsurface inputs — independent model review

Object: `BoundaryPreservation`, `InteriorGeneralPosition`,
`InteriorBigonCriterion`, `DiskSchoenflies`, `InteriorCurveBaer`,
`DisjointIsotopicAnnulus`, `AnnulusCircleClassification`, and `ParallelCopy`.
All eight were judged true for the exact fixed-model interfaces. The L/N
proof chains were checked; neither target was found renamed as an input.
At review time, reservations included certification of the quotient's compact Hausdorff orientable surface and designated intrinsic boundary. The fixed octagon's analytic/orientation/CW certification and the boundary-preservation derivation are now provided; general surface classification remains external. Other source reservations still apply: record simultaneous tameness of a circle
pair, free-homotopy/ambient-isotopy class identification and innermost empty
bigon extraction. `DiskSchoenflies` includes arbitrary boundary contact and
needs the planar bounded-region containment argument, not interior A1 alone.
Peripheral circles require Epstein's full scope; annulus classification
uses surface classification, and parallel copies use a two-sided collar.
No unconditional Lean instances are supplied.

<a id="two-point-disk-twist"></a>
## Four standard two-point disk and twist inputs — independent model review

Object: `DiskArcStraightening`, `TwoStrandBraidGeneration`,
`HalfTwistSquareNormalForm`, and `NonzeroDehnTwistPowerRigidity`.
All four were judged valid as stated. C4d and HR conditional derivations,
two-point-side selection and actual arc recovery were checked. Two-point
same-endpoint arc isotopy needs no homotopy hypothesis. Reservations:
precise relative planar-arc/regular-neighborhood citations and outer-boundary
extension; the quotient-disk identification, square-angle calculation and
marked collar compression establishing unit exponent up to sign; collar
sign independence and marked ambient-isotopy extension for nonzero powers.
The identity class means an actual relative isotopy from identity;
`TwoPointDisk` is a certificate rather than a general regular-neighborhood
package, and the full marked mapping-class quotient includes reversing
homeomorphisms. No unconditional Lean instances are supplied.

<a id="packaging-audit"></a>
## Previous direct release — independent adversarial model and packaging review

Object: the 34-input direct theorem, 14-input sphere interface, semantic
objects and verifier of the preceding release. No new blocking false
specification, cyclic premise or actual kernel shortcut was confirmed.
The conditional chain and fixed-model definitions were accepted within the
stated scope. The reviewer reproduced two verifier bypasses: a proof hole
inside string interpolation and a quoted kernel-skip option. Other findings
were selected-only axiom coverage, an overbroad theorem comment, unpublished
review labels, incomplete core-definition freezing and an imprecise type
documentation pointer. This packaging update fixes those items and records
negative regressions, full declaration checks and complete source freezing.
This review does not certify the paper unconditionally or construct its
classical inputs or general surface classification. Its historical Hatcher applicability gap is bypassed by the internal A-contractibility proof in this final release.


<a id="closed-torus"></a>
## Closed-torus classification and capping bridge — independent model review

Object: `CappedTorusBridge.ClosedTorusCurveBaer`, `ClosedTorusSlopes` and
`ClosedTorusSlopesH` on `CappedTorusModel.StandardTorus = (ℝ/ℤ)²`, with
unparametrized essential circle images, ambient `Motion`, and the project's
`ℕ∞` infimum over finite topologically transverse representatives.
**Verdict: no P0; all three statements are literally true for this Lean model.**
No one-holed-torus, capping, subsurface-intersection or S content is hidden in
their premise statements. The capping homeomorphism, essentiality in both
directions, class bijection, representative avoidance of the entire closed
filling disk, and intersection comparison are project proofs.

For topological ambient Baer the primary source is **Epstein (1966),
Theorem 2.1 with Appendix A1**; torus circles are automatically two-sided.
Farb–Margalit Propositions 1.10–1.11 supply secondary smooth-model references,
with the torus proof only called similar. Classification uses Propositions
1.4–1.5, Epstein 1.7 for essentiality, and §1.2.3 for the determinant formula.
P1 source comments now give Epstein priority. The named conversion sub-claim
**CT-TopologicalDeterminantLowerBound**, `|c ∩ d| ≥ |det|` for finite topological
normal crossings, is recorded in the dependency ledger: local indices ±1
sum to the homological determinant. Linear transverse representatives give
the upper bound; parallel translation gives the diagonal. The review judged
this two-inequality argument valid; the lower-bound remark is neither a
separately stated source theorem nor a Lean proof supplied by this release.

The review checked that, given Jordan–Schoenflies, TorusDichotomy,
InteriorCurveBaer, BoundaryPreservation and ClosedTorusCurveBaer,
`ClosedTorusSlopes ↔ Nonempty TorusSlopes`. Thus the new premise is **exactly
as strong as S transported to the closed torus**, where the textbook applies;
it is not a reduction in logical classification strength. It also checked
`ClosedTorusSlopesH ↔ (ClosedTorusSlopes ∧ ClosedTorusCurveBaer)`.
The single-premise interface is precisely the pair packaged together, with
no extra strength. Homotopy invariance uses Proposition 1.5 plus Baer when
expressed on Lean ambient-isotopy classes.

Historical closed-torus assembly: the retained theorem has **44 parameters**, replacing the old `curveS`
by `closedBaer` and `closedSlopes`; the first 42 parameters, binder information,
types and conclusion match the retained 43-parameter intermediate theorem.
The alternative single-premise interface has **43 parameters** ending in
`closedSlopesH`. These interface facts are machine checked in the release.
The remaining 42 inputs were outside this review's scope. The review does
not construct unconditional Lean instances or certify the whole bundle.


### Dependency-audit constructor coverage

The final packaging audit found no P0 or P1 and one P2: an older independence
scan followed only constant types and values, missing a forbidden premise
hidden in a structure's constructor field. The current shared scanner also
visits all constructors, their types, and all mutual inductive members;
parameter domains receive the same recursive closure. No current mathematical
source used the gap. The two closed-torus inputs, their single-premise packaging
and fifteen bridge declarations pass the expanded check. Kernel-checked memory
fixtures now exercise both actual scanners, nested fields, sibling constructors
and parameter domains; each forbidden fixture must exit with FAIL, while benign
controls pass. These fixtures use immutable environment copies and do not add
project declarations or mathematical premises.

## Classical disk surgery <a id="disk-surgery"></a>

Independent read-only review judged `ProperDiskArcSchoenflies` and
`DiskAlexander` true as literally stated, with no P0 or blocking P1 and no
smuggled controlled-bigon, spectator-pairing or C5s conclusion. Proper-arc
Schoenflies is a standard relative extension-and-gluing corollary, including
exact parameter correspondence; Epstein A1–A2 are not a verbatim citation.
Alexander uses Farb–Margalit Lemma 2.1 with time reversal, for arbitrary
topological disk homeomorphisms fixing the entire boundary. Boundary fixation
does not imply an identity collar or a support closure avoiding marked
boundary points. The project proves the disks, replacement selection,
endpoint crossing control and outside-support extension. At the time of the review neither input had an unconditional Lean proof. The release now proves DiskAlexander without premises; ProperDiskArcSchoenflies remains a retained classical assumption. The independent review reproduced 73 source
checks and the three standard axioms in the final surgery proof.

## Finite simultaneous minimal position <a id="simultaneous-position"></a>

Independent review judged the literal six-punctured-sphere proper-arc premise
true, with no P0 and no surgery or contractibility content. Its citation P1
is addressed by recording Proposition 1.6 and treating the arc/ideal-end case
as a standard extension of the unproved remark in Farb–Margalit §1.2.7,
not a verbatim theorem. The conversion uses ideal-geodesic lift/linking for
simplicity and minimality, cusp tails and compactness for finiteness, labelled
end-compactification transport and closed-square crossing charts. The
relative-boundary half-bigon caveat is irrelevant to marked endpoints with
unfixed germs. Triple points are allowed; only pairwise transversality is
supplied. The mathematical argument is review evidence, not a Lean instance.
This input supplies the final internal Hatcher assembly.

## New project proofs and limits

The new five input derivations, analytic/orientation/CW certification and sharp dimension/facet results are project Lean proofs checked by the complete release verifier. This packaging does not manufacture a new independent mathematical review of the remaining assumptions. DiskAlexander and homotopy lifting are unconditional; the other three derivations depend on retained JordanSchoenflies or ClosedCurveBaer.
