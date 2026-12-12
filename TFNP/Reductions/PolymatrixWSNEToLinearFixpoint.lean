import TFNP.Problems.PolymatrixWSNE
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Recovery
import TFNP.Core.Composition

/-!
# Polymatrix well-supported equilibria reduce to rational fixed points

The circuit adds each pure-action payoff to the corresponding probability
and projects each player's scores onto the simplex. A fixed point is an
exact equilibrium. The recovery map splits the point into player rows and
every recovered rational fits the game verifier's coordinate bound.

## References

Etessami and Yannakakis, Lemma 21 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf),
give the projected update for rational games.
-/

namespace TFNP.PolymatrixWSNEToLinearFixpoint

open Polymatrix PTime.Encoding

private def build (g : PolymatrixWSNE.Instance) : LinearFixpoint.Instance := buildLinearFixpoint g.val

private def recover (p : PolymatrixWSNE.Instance × LinearFixpoint.Answer) : Profile :=
  recoverFixedPoint (p.1.val, p.2)

private theorem cutoff_le (g : Game) (valid : g.valid = true) : (buildLinearFixpoint g).cutoff ≤ g.profileCutoff := by
  rw [LinearFixpoint.Instance.cutoff_eq, Game.profileCutoff_eq, profileCutoffCoefficient]
  calc
    10000 * (buildLinearFixpoint g).sizeMeasure^8 ≤ 10000 * (512 * (g.encodedSize + 1)^5)^8 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (buildLinearFixpoint_size g valid) 8)
    _ = 10000 * 512^8 * (g.encodedSize + 1)^40 := by ring

/-- Fixed-point recovery produces an equilibrium and satisfies the common
profile budget of polymatrix-style problems. The game only needs valid
dimensions and rational entries. -/
theorem recoveredProfile_checked (ε : Rational) (nonnegative : 0 ≤ ε.toRat) (g : Game)
    (valid : g.valid = true) (z : LinearFixpoint.Answer)
    (accepted : LinearFixpoint.IsSolution (buildLinearFixpoint g) z) :
    PolymatrixWSNE.check ε g (recoverFixedPoint (g, z)) = true := by
  cases z with
  | invalidInstance =>
    change (!(buildLinearFixpoint g).valid) = true at accepted
    simp only [buildLinearFixpoint_valid g valid, Bool.not_true, Bool.false_eq_true] at accepted
  | fixedPoint point trace =>
    change LinearFixpoint.IsSolution (buildLinearFixpoint g) (.fixedPoint point trace) at accepted
    let profile := recoverRows (g, point)
    have width := (LinearFixpoint.checked_fixedPoint accepted).2.1.trans (gameCircuit_inputCount g)
    have budget : PolymatrixWSNE.checkBudget g profile = true := by
      simp only [PolymatrixWSNE.checkBudget, List.all_eq_true, decide_eq_true_eq]
      intro row place q member
      have h := LinearFixpoint.checked_point_coordinate_le accepted (recoverRows_mem g point width place member)
      exact h.trans (cutoff_le g valid)
    change (PolymatrixWSNE.checkBudget g profile && checkSupportedProfile ε.normalize g profile) = true
    rw [Bool.and_eq_true]
    exact ⟨budget, recoveredProfile_supported g valid ε nonnegative accepted⟩

private theorem correct (ε : Rational) (nonnegative : 0 ≤ ε.toRat) (g : PolymatrixWSNE.Instance)
    (z : LinearFixpoint.Answer) (accepted : LinearFixpoint.IsSolution (build g) z) :
    PolymatrixWSNE.IsSolution ε g (recover (g, z)) :=
  recoveredProfile_checked ε nonnegative g.val g.property.1 z accepted

ptime_encoding rawRecoveryEncoding : Game × LinearFixpoint.Answer

/-- Input adapter for fixed-point recovery on plain games. -/
def gameRecoveryInput : PairInput Game.binaryEncoding LinearFixpoint.Answer.binaryEncoding :=
  PairInput.ofCanonical rawRecoveryEncoding (by
    intro g z
    change constructor 0 (Game.binaryEncoding.encode g ++
      (LinearFixpoint.Answer.binaryEncoding.encode z ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

@[instance_reducible] private def recoveryEncoding : BinaryEncoding (PolymatrixWSNE.Instance × LinearFixpoint.Answer) where
  encode p := rawRecoveryEncoding.encode (p.1.val, p.2)
  encode_injective x y same := by
    have eq := rawRecoveryEncoding.encode_injective same
    have dataEq := congrArg (fun p : Game × LinearFixpoint.Answer => p.1) eq
    have answerEq := congrArg (fun p : Game × LinearFixpoint.Answer => p.2) eq
    exact Prod.ext (Subtype.ext dataEq) answerEq

private def recoveryInput : PairInput PolymatrixWSNE.instanceEncoding LinearFixpoint.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro g z
    change constructor 0 (Game.binaryEncoding.encode g.val ++ (LinearFixpoint.Answer.binaryEncoding.encode z ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)

/-- Use the same exact fixed-point problem at every nonnegative tolerance. -/
def reduction (ε : Rational) (nonnegative : 0 ≤ ε.toRat) :
    Reduction (PolymatrixWSNE.problem ε) LinearFixpoint.problem :=
  Reduction.ofCompiled build recover
    ⟨retypeCertificate buildLinearFixpoint_tm_certificate Subtype.val build (fun _ => rfl) (fun _ => rfl)⟩ recoveryInput
    ⟨retypeCertificate recoverFixedPoint_tm_certificate (fun p => (p.1.val, p.2)) recover
      (fun _ => rfl) (fun _ => rfl)⟩ (correct ε nonnegative)

end TFNP.PolymatrixWSNEToLinearFixpoint

namespace TFNP

abbrev polymatrixWSNEToLinearFixpointReduction := PolymatrixWSNEToLinearFixpoint.reduction

end TFNP
