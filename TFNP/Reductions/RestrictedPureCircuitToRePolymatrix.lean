import TFNP.Reductions.RestrictedPureCircuitToRePolymatrix.Graph
import TFNP.Reductions.RestrictedPureCircuitToRePolymatrix.Maps
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Recovery

/-!
# RestrictedPureCircuit reduces to the paper's restricted polymatrix games

Use the integer matrices from Appendix A and interpret every answer
as a probability of action one at each gate wire. An exact zero or one
becomes the corresponding Boolean value. Every other probability becomes
indeterminate. Malformed circuits map to the empty game and recover
the invalid-instance answer.

## References

Batziou, Fearnley, Ghosh and Savani, Theorem 1 and Appendix A of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.RestrictedPureCircuitToRePolymatrix

open PTime.Encoding Polymatrix
open RestrictedPolymatrixWSNE (GameData matrixProfileEncoding)
open RestrictedPureCircuitToRestrictedPolymatrixWSNE (recover recoverAssignment assignment_eq)

def build (x : RestrictedPureCircuit.Instance) : RePolymatrix.Instance :=
  ⟨buildData x, by
    by_cases valid : x.valid = true
    · simpa only [buildData, valid, ↓reduceIte] using build_wellFormed x valid
    · simp [buildData, valid, RePolymatrix.WellFormed]⟩

private theorem correct (ε : Rational) (threshold : ε.toRat < 1 / 2)
    (x : RestrictedPureCircuit.Instance) (p : RePolymatrix.Answer)
    (accepted : RePolymatrix.IsSolution ε (build x) p) :
    RestrictedPureCircuit.IsSolution x (recover (x, p)) := by
  by_cases valid : x.valid = true
  · have checked : RePolymatrix.checkProfile ε.normalize (build x).val.game p = true :=
      (Bool.and_eq_true_iff.mp accepted).2
    obtain ⟨_, width, probabilities, _, supported⟩ :=
      (RePolymatrix.checkProfile_iff ε.normalize (build x) p).mp checked
    have game_eq : (build x).val.game = buildGame x := by simp [build, buildData, valid]
    rw [game_eq] at width supported
    have semantic := decoded_gates x (fun i => (probabilityAt p i).toRat) ε.toRat valid threshold
      (fun i => (probabilityAt_unit p probabilities i).2)
      (fun i hi => by
        have support := supported i (show i < (buildGame x).players.length from hi)
        simpa only [Rational.normalize_toRat] using support)
    have len : (recoverAssignment p).length = x.circuit.nodes.length := by
      simpa only [recoverAssignment, List.length_map, buildGame] using width
    simp only [recover, valid, ↓reduceIte, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨True.intro, len⟩, by
      rw [assignment_eq x p width (fun i _ => (probabilityAt_unit p probabilities i).1)]
      exact semantic⟩
  · simp [recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, valid]

ptime_encoding recoveryEncoding : RestrictedPureCircuit.Instance × RePolymatrix.Answer

end TFNP.RestrictedPureCircuitToRePolymatrix

namespace TFNP

open PTime.Encoding RestrictedPureCircuitToRePolymatrix
open RestrictedPureCircuitToRestrictedPolymatrixWSNE (recover recover_tm_certificate)
open RestrictedPolymatrixWSNE (matrixProfileEncoding)

def restrictedPureCircuitToRePolymatrixReduction (ε : Rational) (threshold : ε.toRat < 1 / 2) :
    Reduction RestrictedPureCircuit.problem (RePolymatrix.problem ε) :=
  Reduction.ofCompiled build recover
    ⟨retypeCertificate buildData_tm_certificate id build (fun _ => rfl) (fun _ => rfl)⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x p
      change constructor 0 (RestrictedPureCircuit.Instance.binaryEncoding.encode x ++
        (matrixProfileEncoding.encode p ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ (correct ε threshold)

end TFNP
