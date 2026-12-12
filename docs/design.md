# TFNPlib library design

TFNPlib contributors write reductions between ordinary Lean types. Each reduction computes a target instance, turns **any** valid target answer into a source answer, and carries PTime certificates for both programs. The complexity theorems compose these typed reductions directly. Binary encodings fix the size measure and the inputs and outputs of PTime's machines.

The library covers PPAD, PLS, CLS, EOPL, UEOPL, PPA, and PPP. Its results include CLS = EOPL = PPAD ∩ PLS and PPAD-completeness of additive ε-well-supported Nash equilibrium in polymatrix games for each fixed rational 0 ≤ ε < 1/3. [Theorem index](theorem-index.md) · [Reduction maps](reduction-maps/README.md)

## What a contributor implements

A typed `Problem` fixes the instance and answer types, their encodings, and a relation `IsSolution x a`. It carries one polynomial `answerBound` and a proof that it bounds the encoded length of every solution in terms of the encoded instance length. On ordinary records and inductive types, derive `PTime.Encoding.BinaryEncoding` or use `ptime_encoding` for the concrete type expression. A problem module exports its named problem. A reduction module exports two executable Lean functions, supplies a PTime certificate for each, and proves a theorem about the source-level functions. It reuses or composes certificates when available and uses compact compilation for final maps whose consumers use only the certificates. For example, the correctness theorem for the game reduction says that decoding any ε-WSNE of the constructed game gives a satisfying assignment to the source Pure-Circuit instance.

```lean
import PTime.TM.Raw

namespace TFNP
open PTime
open PTime.Encoding (BinaryEncoding)

abbrev Bits := TM.Raw.Bits

structure Problem where
  Instance : Type
  Answer : Type
  encoding : BinaryEncoding Instance
  answerEncoding : BinaryEncoding Answer
  IsSolution : Instance → Answer → Prop
  answerBound : TM.PolynomialBound
  answer_length_le : ∀ x a, IsSolution x a →
    (answerEncoding.encode a).length ≤ answerBound.eval (encoding.encode x).length

abbrev Certified {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β)
    (f : α → β) : Prop :=
  Nonempty (@TM.Certificate α (fun _ => β) a (fun _ => b) f)

structure PairInput {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) where
  encoding : BinaryEncoding (α × β)
  assemble : Bits → Bits
  certified : Nonempty (TM.Raw.Certificate assemble)
  agrees : ∀ x y, assemble (Encoding.frame (a.encode x) ++ b.encode y) =
    encoding.encode (x, y)

structure Reduction (A B : Problem) where
  map : A.Instance → B.Instance
  recover : A.Instance × B.Answer → A.Answer
  map_certified : Certified A.encoding B.encoding map
  recover_certified : Certified (pairEncoding A.encoding B.answerEncoding) A.answerEncoding recover
  correct : ∀ x z, B.IsSolution (map x) z → A.IsSolution x (recover (x, z))

end TFNP
```

The core recovery certificate uses `pairEncoding`, which writes `Encoding.frame (a.encode x) ++ b.encode y` for the pair `(x, y)`. The common internal format lets compositions recover each field by a certified scan. To package a recovery function compiled by PTime, pass its generated `_tm_certificate` to `Reduction.ofCompiled` with a `PairInput` adapter. `PairInput.ofCanonical` handles the ordinary constructor-tagged pair. Its checked assembler consumes the framed first field, writes the constructor tag, and preserves both payloads. The same adapter serves the two-argument verifier.

Write composition in `second.comp first` order. For `r : Reduction A B` and `s : Reduction B C`, the forward map computes `s.map (r.map x)`. Recovery computes `r.recover (x, s.recover (r.map x, z))`. Prove the semantic equation by applying the two correctness fields. Prove identity, composition, and the necessary pairing, projection and copying certificates generically. Use `TM.Certificate.comp` and its intermediate output-length bound when sequencing machines. Each end-to-end result then composes the existing certificates.

## Defining a class from a problem

Each class module gives the class name and its defining problem in one declaration. The PPAD module uses `tfnp_class PPAD from endOfLine`. It generates the following public names in the current namespace.

| Generated name | Meaning |
| --- | --- |
| `InPPAD A` | `A ≤ₛ endOfLine` |
| `PPADHard B` | `endOfLine ≤ₛ B` |
| `PPADComplete A` | `InPPAD A ∧ PPADHard A` |
| `PPAD` | The set of members, for statements such as `PPAD ⊆ PPA`. |

State the strongest membership theorem directly. For example, `pureCircuit : FNPProblem` packages its balanced search relation and certified verifier. A proof of `InPPAD pureCircuit` consists solely of the reduction to EndOfLine. EndOfLine's totality is established once when defining PPAD. Hardness accepts any underlying `Problem`, including one whose verifier is still under development.

```lean
namespace TFNP
open PTime

structure Verifier (A : Problem) where
  check : A.Instance × A.Answer → Bool
  input : PairInput A.encoding A.answerEncoding
  certified : Certified input.encoding Encoding.boolBinaryEncoding check
  correct : ∀ x a, check (x, a) = true ↔ A.IsSolution x a

def Total (A : Problem) : Prop := ∀ x, ∃ a, A.IsSolution x a

infix:50 " ≤ₛ " => fun A B => Nonempty (Reduction A B)

theorem Reduction.total {A B : Problem} (r : Reduction A B) (hB : Total B) :
    Total A := by
  intro x
  obtain ⟨z, hz⟩ := hB (r.map x)
  exact ⟨r.recover (x, z), r.correct x z hz⟩

abbrev FNPProblem := {A : Problem // Nonempty (Verifier A)}
abbrev TFNPProblem := {A : FNPProblem // Total A.val}
abbrev SearchClass := Set FNPProblem

def GeneratedBy (Q : TFNPProblem) : SearchClass := {A | A.val ≤ₛ (Q : Problem)}

def HardFor (Q : TFNPProblem) (B : Problem) : Prop := (Q : Problem) ≤ₛ B
def CompleteFor (Q : TFNPProblem) (A : FNPProblem) : Prop :=
  A ∈ GeneratedBy Q ∧ HardFor Q A.val

open Lean in
macro "tfnp_class " cls:ident " from " anchor:term : command => do
  let member := mkIdentFrom cls (cls.getId.appendBefore "In")
  let hard := mkIdentFrom cls (cls.getId.appendAfter "Hard")
  let complete := mkIdentFrom cls (cls.getId.appendAfter "Complete")
  `(noncomputable section
      abbrev $cls : SearchClass := GeneratedBy $anchor
      abbrev $member (A : FNPProblem) : Prop := A ∈ GeneratedBy $anchor
      abbrev $hard : Problem → Prop := HardFor $anchor
      abbrev $complete : FNPProblem → Prop := CompleteFor $anchor
    end)

end TFNP
```

A problem module packages its underlying `P : Problem` and verifier `v : Verifier P` as `⟨P, ⟨v⟩⟩ : FNPProblem`. Only the defining problem of a generated class needs a totality witness at class declaration time. For example, `endOfLine : TFNPProblem` pairs the verified EndOfLine problem with its parity proof. Use the same command with the other defining problems, for example `tfnp_class PLS from localOpt`.

For StrongSperner, compose `strongSpernerToPureCircuitReduction` with the reduction supplied by `pureCircuit_inPPAD` and publish `strongSperner_inPPAD`. Its source verifier checks every submitted answer, including answers outside the image of recovery. If a proof needs an actual existence statement, `r.total endOfLine.property` yields `Total strongSperner` from the composed reduction `r` to EndOfLine. [Megiddo and Papadimitriou, §1, definition of TFNP](https://theory.stanford.edu/~megiddo/pdf/papadimX.pdf)

Prove the reduction laws once for `GeneratedBy`, `HardFor`, and `CompleteFor`. Given `endOfLine ≤ₛ B`, every PPAD member reduces to `B` by composition. Conversely, a target to which every member reduces is hard in the generated sense because identity makes EndOfLine a member. The same reasoning shows that one reduction between defining problems suffices for class inclusion.

For the published problems, use explicit finite data and spell out the domain. A circuit type can enforce matching port widths by construction. With the explicit records used here, an EndOfLine record with incompatible widths admits a locally checkable `invalidInstance` answer. UniqueEndOfPotentialLine admits the published violation witnesses. Putting a proof of line uniqueness inside `Instance` would change it into a promise problem. The same issue arises if an answer type hides a hard-to-check condition in an erased proof.

## Problems that define the classes

Declare each class with `tfnp_class` applied to its certified defining problem. In the table, circuit ports have explicit widths and each vertex has exactly the indicated number of bits. When a record type admits invalid data, the problem specifies which answers it accepts on those records.

| Class | Defining problem | Accepted answers on well-formed instances |
| --- | --- | --- |
| PPAD | `EndOfLine` with circuits `S,P : n → n` (widths in bits), `P(0) = 0 ≠ S(0)` | A vertex `v` with `P(S(v)) ≠ v`, or with `v ≠ 0` and `S(P(v)) ≠ v`. The first case can return zero. |
| PPA | `Leaf` with a circuit listing at most two candidate neighbors per vertex | Another degree-one vertex given that zero has degree one. Keep distinct non-self neighbors listed at both ends. Degree counts neighbors in this simple undirected graph. |
| PPP | `Pigeon` with a circuit `F : n → n` | A preimage of zero, or two distinct inputs with the same image. Use both constructors. Totality follows because an injective self-map of a finite set is onto. |
| PLS | `LocalOpt` with next-state and unsigned cost circuits `S,V : n → n` | A vertex `v` with `V(S(v)) ≥ V(v)`. A global minimum proves totality for this minimization convention. |
| EOPL | `EndOfPotentialLine` with successor, predecessor, and potential circuits | An EndOfLine inconsistency or a consistent nontrivial edge along which the potential fails to increase. |
| UEOPL | `UniqueEndOfPotentialLine` with successor, predecessor, and potential circuits | The proper answer U1 or any of UV1, UV2, UV3, with the paper's predicates. UV1 witnesses a non-increasing consistent edge, UV2 a predecessor inconsistency away from zero, and UV3 a pair of vertices with equal or interleaving potentials subject to its activity guards. |
| CLS | `ContinuousLocalOpt` on the 3-dimensional unit cube, with update `f`, potential `p`, positive tolerance `ε` and Lipschitz bound `L` | A bounded rational point with `p(f(x)) ≥ p(x) − ε`, or a bounded rational pair witnessing an `L`-Lipschitz violation for `p` or `f`. |

The discrete anchors follow the parity and pigeonhole formulations, circuit Localopt, and the total UniqueEOPL definition. The reduction from UniqueEndOfPotentialLine to EndOfPotentialLine uses the identity instance map. An EOPL answer yields a U1, UV1, or UV2 answer for UEOPL. [Papadimitriou, *On the complexity of the parity argument*](https://www.sciencedirect.com/science/article/pii/S0022000005800637) · [Fearnley et al., §3.1, circuit Localopt](https://arxiv.org/pdf/2011.01929) · [Fearnley et al., §2, *Unique End of Potential Line*](https://arxiv.org/pdf/1811.03841) · [Verified reduction](../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean)

The defining problem for CLS uses well-behaved arithmetic circuits, rationals with binary-encoded numerator and denominator, and the Euclidean norm. It clamps the outputs of the update and potential circuits to the cube and unit interval, respectively. The verifier compares squared distances exactly. [Daskalakis and Papadimitriou, *Continuous Local Search*](https://people.csail.mit.edu/costis/CLS.pdf) · [Fearnley et al., *The Complexity of Gradient Descent*](https://arxiv.org/abs/2011.01929) · [ContinuousLocalOpt](../TFNP/Problems/ContinuousLocalOpt.lean)

The continuous totality proof uses a rational mesh of size `h = 1/m` with `2 L h ≤ ε`. Let `x` minimize `p` on the finite grid and round `f(x)` to a grid point `q` at distance at most `2h`. If `x` fails the local-optimum test, then `p(q) ≥ p(x) > p(f(x)) + ε`, so `q` and `f(x)` witness a Lipschitz violation. The encoded sizes of `L` and `ε` bound the grid coordinate bit count, and the evaluator's output-length bound covers `f(x)`. [Bounded totality](../TFNP/Problems/ContinuousLocalOpt/BoundedTotality.lean)

## Class containments and equalities

The reductions from ContinuousLocalOpt to EndOfLine and LocalOpt place CLS in PPAD ∩ PLS. A problem reducing to both factors reduces to their `EitherSolution` problem by pairing its two instance maps and dispatching recovery on the returned answer tag. For the reverse inclusion, the ranked-network reduction sends `EitherSolution SinkOfDag EndOfLine` to EndOfPotentialLine. The continuous staircase reduction from EndOfPotentialLine to ContinuousLocalOpt closes the chain. [Göös et al., *Further Collapses in TFNP*, Theorem 1](https://arxiv.org/pdf/2202.07761) · [Class containments](../TFNP/Results/Containments.lean) · [Class equalities](../TFNP/Results/Collapse.lean)

## Boolean circuits and the two EndOfLine reductions

A Boolean circuit has a topologically ordered gate list, binary wire references, and explicit lists of input ports and output wires. Explicit ports bound the vertex width by the encoded instance size even when a circuit ignores its inputs. The circuit builders come with evaluation equations and validity and size bounds. [Circuit definition](../TFNP/Data/Circuit/Boolean.lean) · [Builders](../TFNP/Data/Circuit/Builder.lean)

**EndOfLine ≤ₛ Leaf.** On a well-formed input, first test `P(S(0)) ≠ 0`. If so, zero already solves EndOfLine. Emit a fixed two-vertex LEAF instance and have recovery return zero. Otherwise, keep exactly the arcs `v → w` with `v ≠ w`, `S(v) = w`, and `P(w) = v`. Zero now has one outgoing arc and no incoming arc. Make the target vertex width `n+1`. For each kept arc, build the undirected path

```text
(0, v) ── (1, v) ── (0, w)
```

The circuit computes the neighbors of one queried vertex using local calls to `P` and `S`. A midpoint has degree zero or two. At an original vertex, degree is indegree plus outdegree, even when two vertices form a directed two-cycle. The target start is still all zeros. Every other leaf therefore yields an original nonzero vertex with exactly one incident arc, which satisfies an EndOfLine mismatch. The recovery map drops the tag in this branch, establishing `ppad_subset_ppa`. [Verified reduction](../TFNP/Reductions/EndOfLineToLeaf.lean)

**SinkOfLine ≤ₛ Pigeon.** Use the same start test and kept arcs. If the test fails, use a fixed identity circuit and return zero. Otherwise emit the circuit `F(v) = w` when `v → w` is kept, and `F(v) = v` when there is no outgoing arc. Zero has no preimage. At most one of the two collision inputs can reach the common image by a kept arc, since that image has at most one predecessor. Recovery returns an input at which the successor-then-predecessor equation fails. An invalid source record maps to a valid identity circuit and recovery returns `invalidInstance`. This yields `ppads_subset_ppp`, while composing through EndOfLine → SinkOfLine yields `ppad_subset_ppp`. The direct EndOfLine reduction reuses the same maps and certificates. [SinkOfLine reduction](../TFNP/Reductions/SinkOfLineToPigeon.lean) · [EndOfLine reduction](../TFNP/Reductions/EndOfLineToPigeon.lean)

## Repository layout and publication

The Lake package `tfnplib` has Lean root `TFNP` and a default target that imports the catalogue. Contributors build the module they are editing by selecting that file or module as their Lake target. The manifest pins PTime by its public repository. A problem owns its encodings, answer bound, and verifier. A directed reduction owns its maps and correctness proof, and each public result names its proof route. [Targeted build guide](../CONTRIBUTING.md)

```text
TFNP.lean                                public catalogue
TFNP/Core/{Definitions,Problem,Composition,Encodings,Classes}.lean
TFNP/Data/                               shared instance and answer models, organized by object
TFNP/Data/Circuit/                       Boolean and rational circuits, evaluators and builders
TFNP/Data/Polymatrix/                    polymatrix games, profile operations and two-action embeddings
TFNP/Problems/                           EndOfLine, LocalOpt, SinkOfDag, Leaf, Pigeon, ContinuousLocalOpt,
                                         EndOfPotentialLine, UniqueEndOfPotentialLine, EitherSolution
TFNP/Problems/{StrongSperner,PureCircuit,PolymatrixWSNE,LinearFixpoint}.lean
TFNP/Problems/{RestrictedPureCircuit,RestrictedPolymatrixWSNE}.lean
TFNP/Classes/{PPAD,PLS,CLS,UEOPL,PPA,PPP,EOPL}.lean
TFNP/Reductions/                         public reductions and their supporting modules
TFNP/Reductions/RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean
TFNP/Results/Containments.lean            shared class inclusions
TFNP/Results/Collapse.lean                class equalities and their reduction criteria
TFNP/Results/<Class>/<Problem>/           Containment.lean, Hardness.lean, Completeness.lean
docs/                                    design, contributor example, theorem index
```

Problem modules import the core and the data structures they use. Class modules import their defining problems. A reduction imports its endpoints. Results import the classes and reductions they use. Long constructions such as StrongSperner to Pure-Circuit may split into supporting files under the reduction's name, with one public reduction export.

Place shared data and operations according to the assumptions they use. A payoff formula for a polymatrix game belongs in `Data/Polymatrix/`, and the checker for the bipartite degree-three restriction belongs in `Problems/RestrictedPolymatrixWSNE/`. Put constructions and proofs specific to a reduction with that reduction. A reusable model can start in `Data/` with its first problem, giving subsequent problems a stable import path. [Shared data modules](module-layout.md#shared-data-modules)

Follow the contributor guide for the section order, public declarations, and imports in each kind of Lean file. Cite the primary source where a module introduces a published variant, construction, or theorem. The guide includes a citation for the restricted PureCircuit-to-game reduction and a complete example of a result module. [TFNPlib module layout](module-layout.md)

### Intermediate search problems

Publish an intermediate search problem when researchers could use its statement independently of the proof that introduced it. Evidence includes independent study in the literature, a standalone complexity result the contribution formalizes, a role as a class definition, or a clear use as an endpoint for other reductions. A problem can qualify on its first use in the library. Give a public intermediate its own problem specification and verifier, expose its incident reductions, and publish the established classifications. Compose chains of public reductions in the results that use them.

Keep intermediate stages used to carry a construction invariant under `TFNP/Reductions/<Source>To<Target>/`. Use typed intermediate problems, encodings, and certified steps where they support correctness or composition. Expose the composed reduction between the public endpoints, document the stages under that reduction, and link that single edge in the class maps. Start with an internal stage when its independent use is unclear. Promote it when the mathematical statement has a clear use of its own.

The restricted bimatrix to 3-sparse win–lose reduction uses typed stages to track progressively tighter payoff restrictions. Its final type-two simulation needs a stronger column invariant established by the preceding passes. The PPAD map records the end-to-end reduction, and its module documents the internal route. [Sparse bimatrix reduction](../TFNP/Reductions/ReBimatrixToSparseWinLoseBimatrixWSNE.lean)

Finding a panchromatic simplex in a succinctly described Sperner coloring is a standalone search problem. The fixed-point route factors as `LinearFixpoint → Brouwer → KuhnSperner → EndOfLine`. `Brouwer` accepts a small sup-norm residual for a clamped nonlinear arithmetic circuit, or a pair of mesh points violating the supplied Lipschitz bound. The instance specifies a binary mesh denominator and gives checked multiplication weights for exact trace evaluation. `LinearFixpoint → Brouwer` chooses the precision for exact linear recovery and uses the trace from the submitted approximate fixed point. [Brouwer statement](../TFNP/Problems/Brouwer.lean) · [Linear recovery](../TFNP/Reductions/LinearFixpointToBrouwer.lean)

`KuhnSperner` takes a Boolean label circuit and a binary side length. Its witness gives a full-dimensional simplex with all colors. In the Brouwer reduction, label the mesh by displacement and recover from a panchromatic simplex by checking the local Lipschitz inequalities. The discrete reduction builds EndOfLine by following oriented facets of the triangulation. Grid adjacency routines, gate gadgets, and circuit builders belong with the reductions that use them. [KuhnSperner statement](../TFNP/Problems/KuhnSperner.lean)

### Stable result paths

Publish each problem classification at `TFNP/Results/<Class>/<Problem>/<Kind>.lean`. Put the class first because a contributor proving PPAD-hardness typically starts by looking for another PPAD-hard problem to reduce from. The `PPAD/` directory collects those results across problems. A problem-first directory would make it easier to see everything known about one problem. Provide that view in the theorem index, with one row per problem and links to its results grouped by class. Each problem has a single definition under `Problems/`, and its reductions can serve results in several classes.

Reserve three filenames for each **class–problem pair** from its first contribution. For `PPAD/PolymatrixWSNE/` they have the following meanings. The theorem names include the class so that they also identify the claim in Lean's `TFNP` namespace.

| Filename | Principal theorem | Proof imported or constructed |
| --- | --- | --- |
| `Containment.lean` | `polymatrixWSNE_inPPAD` | The game is in PPAD via a reduction to EndOfLine. |
| `Hardness.lean` | `polymatrixWSNE_ppadHard` | EndOfLine reduces to the game. |
| `Completeness.lean` | `polymatrixWSNE_ppadComplete` | Import the two sibling modules and pair their theorems at the stated ε. |

Create a file when its theorem is proved. A first hardness contribution goes straight into `Hardness.lean`. Adding containment and completeness later adds two siblings and preserves the original import path and theorem name. A second class gets its own directory. For example, `Results/PPAD/ContinuousLocalOpt/Containment.lean` and `Results/PLS/ContinuousLocalOpt/Containment.lean` can each be imported independently. Shared class inclusions such as `ppad_subset_ppa` are available from `Results/Containments.lean`. Class equalities and their reduction criteria are in `Results/Collapse.lean`.

### Results for every problem

Every public search problem gets a named classification theorem and a row in the problem-first theorem index. This includes class-defining problems, published intermediate problems, and independently useful restricted variants. Publish each established direction. When both directions are available for a TFNP problem, export all three theorems so contributors can import membership, hardness, or completeness directly. A parameterized family such as polymatrix WSNE gets theorems quantified over ε and an index entry stating their range.
