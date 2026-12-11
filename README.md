# TFNPlib

TFNPlib is a library of Lean formalized containment and hardness results for the computational complexity classes within TFNP. Currently we have results for:

* [PPAD](docs/reduction-maps/PPAD.md) defined by [EndOfLine](TFNP/Problems/EndOfLine.lean)
* [PPADS](docs/reduction-maps/PPADS.md) defined by [SinkOfLine](TFNP/Problems/SinkOfLine.lean)
* [PLS](docs/reduction-maps/PLS.md) defined by [LocalOpt](TFNP/Problems/LocalOpt.lean)
* [PPA](docs/reduction-maps/PPA.md) defined by [Leaf](TFNP/Problems/Leaf.lean)
* [PPP](docs/reduction-maps/PPP.md) defined by [Pigeon](TFNP/Problems/Pigeon.lean)
* [CLS](docs/reduction-maps/CLS.md) defined by [ContinuousLocalOpt](TFNP/Problems/ContinuousLocalOpt.lean) and proved within the library to be equal to [EOPL](TFNP/Problems/EndOfPotentialLine.lean) and [PPAD ∩ PLS](TFNP/Problems/SinkOfDagOrEndOfLine.lean)
* [UEOPL](docs/reduction-maps/UEOPL.md) defined by [UniqueEndOfPotentialLine](TFNP/Problems/UniqueEndOfPotentialLine.lean)

Results consist of polynomial-time reductions between problems in the library. As usual, a problem P is hard for a class if there is a chain  of reductions from the defining problem of that class to P, and P is contained in the class if there is a chain of reductions from P to the defining problem. Proof that the reduction runs in polynomial time is provided by the [PTime](https://github.com/jfearnley/PTime) library.

## Contribute!

The library is open for contributions. If you want to formalize your own result with TFNP, point your agent at this repository and tell it what you want to prove. Send a pull request when you're done. If you're an agent, look at the [Contributor guide](CONTRIBUTING.md) and [AGENTS.md](AGENTS.md) before continuing.

## How it works

Reductions are carried out on ordinary Lean types. Each problem is defined by:

```lean
structure Problem where
  Instance : Type
  Answer : Type
  encoding : BinaryEncoding Instance
  answerEncoding : BinaryEncoding Answer
  IsSolution : Instance → Answer → Prop
  answerBound : TM.PolynomialBound
  answer_length_le : ∀ x a, IsSolution x a →
    (answerEncoding.encode a).length ≤ answerBound.eval (encoding.encode x).length
```

The `Instance` type gives the set of possible instances for the problem, and the `Answer` type gives the set of answers, and these are each given binary encodings that will be used when they are presented to a Turing machine. The `IsSolution x a` predicate determines whether answer `a` is a solution to instance `x`, and the `answer_length_le` property insists that the size of the encoding of every solution `a` is polynomial in the size of the encoding of `x`.

The definition so far does not guarantee that the problem lies in FNP. This is handled by:

```lean
structure Verifier (A : Problem) where
  check : A.Instance × A.Answer → Bool
  input : PairInput A.encoding A.answerEncoding
  certified : Certified input.encoding Encoding.boolBinaryEncoding check
  correct : ∀ x a, check (x, a) = true ↔ A.IsSolution x a

abbrev FNPProblem := {A : Problem // Nonempty (Verifier A)}
```

A `Verifier` shows that the answers for a problem can be checked in polynomial time. The `check` function is the verifier, and `certified` is a certificate that it runs in polynomial time when its inputs are encoded by `input`. `correct` asserts that the verifier correctly recognizes solutions. The problems in FNP are then exactly the problems that have verifiers.


A reduction from problem `A` to problem `B` is given by:

```lean
structure Reduction (A B : Problem) where
  map : A.Instance → B.Instance
  recover : A.Instance × B.Answer → A.Answer
  map_certified : Certified A.encoding B.encoding map
  recover_certified : Certified (pairEncoding A.encoding B.answerEncoding) A.answerEncoding recover
  correct : ∀ x z, B.IsSolution (map x) z → A.IsSolution x (recover (x, z))
```

The `map` function maps an instance of `A` to an instance of `B`, and the `recover` function maps a solution of `B` back to a solution of the original instance of `A`. The fact that both `map` and `recover` can be computed in polynomial time is given by `map_certified` and `recover_certified`, which consist of certificates provided by the [PTime](https://github.com/jfearnley/PTime) library. The correctness of the reduction is given by `correct`, which states that if we have a solution `z` of the mapped instance of `B`, then we can recover a solution to the original instance of `A`.
