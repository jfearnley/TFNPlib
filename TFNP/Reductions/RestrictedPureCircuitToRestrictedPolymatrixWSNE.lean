import TFNP.Problems.RestrictedPolymatrixWSNE
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Graph
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Recovery

/-!
# RestrictedPureCircuit to restricted polymatrix WSNE

The constructed game is normalized, bipartite, and has at most three
interactions per player. For any fixed tolerance below one third, each
accepted rational profile decodes to a valid circuit assignment.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Theorem 4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PTime PTime.Encoding Polymatrix

private def emptyGame : RestrictedPolymatrixWSNE.GameData :=
  ⟨⟨[], []⟩, []⟩

def buildData (x : RestrictedPureCircuit.Instance) : RestrictedPolymatrixWSNE.GameData :=
  if x.valid then ⟨build x, x.colors⟩ else emptyGame

ptime_compile_compact buildData

private theorem build_validPayoffs (x : RestrictedPureCircuit.Instance) :
    (build x).edges.all Edge₂.validPayoffs = true := by
  have none : Matrix₂.zero.valid = true := by simp [Matrix₂.valid, Matrix₂.zero, Rational.zero, Rational.valid_iff]
  have notValid : notMatrix.valid = true := by simp [Matrix₂.valid, notMatrix, Rational.valid_iff]
  have andValid : andMatrix.valid = true := by simp [Matrix₂.valid, andMatrix, Rational.valid_iff]
  have leftValid : purifyLeftMatrix.valid = true := by simp [Matrix₂.valid, purifyLeftMatrix, Rational.valid_iff]
  have rightValid : purifyRightMatrix.valid = true := by simp [Matrix₂.valid, purifyRightMatrix, Rational.valid_iff]
  apply List.all_eq_true.mpr
  intro edge member
  obtain ⟨gate, _, occurs⟩ := List.mem_flatMap.mp member
  have allowed : (gateEdges gate).all Edge₂.validPayoffs = true := by
    cases gate <;> simp [gateEdges, Edge₂.validPayoffs, Edge₂.incentive, none, notValid, andValid, leftValid, rightValid]
  exact List.all_eq_true.mp allowed edge occurs

private theorem typed (x : RestrictedPureCircuit.Instance) :
    (buildData x).game.validGraph (buildData x).colors = true ∧
      (buildData x).game.edges.all Edge₂.validPayoffs = true ∧ (buildData x).game.Normalized := by
  by_cases valid : x.valid = true
  · simpa only [buildData, valid, ↓reduceIte] using
      And.intro (build_validGraph x valid) (And.intro (build_validPayoffs x) (build_normalized x valid))
  · simp [buildData, valid, emptyGame, TwoActionGame.validGraph, TwoActionGame.Normalized]

def buildInstance (x : RestrictedPureCircuit.Instance) : RestrictedPolymatrixWSNE.Instance :=
  ⟨buildData x, typed x⟩

theorem correct (ε : Rational) (threshold : ε.toRat < 1 / 3)
    (x : RestrictedPureCircuit.Instance) (answer : RestrictedPolymatrixWSNE.Answer)
    (solution : RestrictedPolymatrixWSNE.IsSolution ε (buildInstance x) answer) :
    RestrictedPureCircuit.IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · have h := solution
    simp only [RestrictedPolymatrixWSNE.IsSolution, RestrictedPolymatrixWSNE.check, RestrictedPolymatrixWSNE.checkCanonical,
      buildInstance, Bool.and_eq_true, buildData, valid, ↓reduceIte] at h
    exact recover_of_checkedProfile x ε.normalize (by simpa using threshold) answer h.2
  · simp [recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, valid]

ptime_encoding recoveryEncoding : RestrictedPureCircuit.Instance × RestrictedPolymatrixWSNE.Answer

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

namespace TFNP

open PTime.Encoding RestrictedPureCircuitToRestrictedPolymatrixWSNE in
def restrictedPureCircuitToRestrictedPolymatrixWSNEReduction (ε : Rational) (threshold : ε.toRat < 1 / 3) :
    Reduction RestrictedPureCircuit.problem (RestrictedPolymatrixWSNE.problem ε) :=
  Reduction.ofCompiled buildInstance recover
    ⟨retypeCertificate buildData_tm_certificate id buildInstance (fun _ => rfl) (fun _ => rfl)⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (RestrictedPureCircuit.Instance.binaryEncoding.encode x ++
        (RestrictedPolymatrixWSNE.matrixProfileEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ (correct ε threshold)

end TFNP
