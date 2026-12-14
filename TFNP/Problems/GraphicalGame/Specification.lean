import TFNP.Core.Branch
import TFNP.Data.GraphicalGame.Basic
import Mathlib.Tactic.Ring

/-!
# Additive approximate equilibria of two-action graphical games

A valid instance is a normalized rational graphical game. An answer gives
one rational mixing probability per player, within a polynomial encoding
budget for the fixed tolerance. The Nash verifier checks the gains from
switching to either pure action. The well-supported verifier checks a
pure-action payoff gap for each action in the support.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §§2.1, 3 and 4 of
[Tight Inapproximability for Graphical Games](https://arxiv.org/abs/2209.15151v1).
-/

namespace TFNP.GraphicalGame

open PTime PTime.Encoding

inductive Equilibrium where
  | nash
  | wellSupported
  deriving Repr, BinaryEncoding

def nashAt (ε p zero one : Rational) : Bool :=
  (p.mulRaw (zero.subRaw one)).le ε &&
  ((Rational.one.subRaw p).mulRaw (one.subRaw zero)).le ε

def wellSupportedAt (ε p zero one : Rational) : Bool :=
  (Rational.one.le p || (one.subRaw zero).le ε) &&
  (p.le Rational.zero || (zero.subRaw one).le ε)

def checkPayoffs (kind : Equilibrium) (ε probability zero one : Rational) : Bool :=
  match kind with
  | .nash => nashAt ε probability zero one
  | .wellSupported => wellSupportedAt ε probability zero one

def checkPlayer (kind : Equilibrium) (ε : Rational) (p : Profile)
    (player : Player) (index : Nat) : Bool :=
  checkPayoffs kind ε (probabilityAt p index) (player.score p false) (player.score p true)

def answerCap (ε : Rational) (g : Game) : Nat :=
  256 * (ε.denominator + 1) * (g.players.length + 1) * (g.players.length + 1)

def check (kind : Equilibrium) (ε : Rational) (g : Game) (p : Profile) : Bool :=
  mixed g p &&
  p.all (fun q => q.encodedLength ≤ answerCap ε g) &&
  ((0 < ε.denominator) &&
    (g.players.zipIdx 0).all (fun (player, index) => checkPlayer kind ε p player index))

def WellFormed (g : Game) : Prop := g.valid = true

def WinLose (g : Game) : Prop := WellFormed g ∧ g.winLose = true

abbrev Instance := {g : Game // WellFormed g}

@[instance_reducible] def instanceEncodingFor (admissible : Game → Prop) :
    BinaryEncoding {g : Game // admissible g} :=
  restrictedEncoding Game.binaryEncoding admissible

private theorem answer_length (kind : Equilibrium) (ε : Rational) (admissible : Game → Prop)
    (g : {g : Game // admissible g}) (p : Profile) (accepted : check kind ε g.val p = true) :
    (profileEncoding.encode p).length ≤
      (TM.PolynomialBound.mk (260 * (ε.denominator + 1)) 3).eval
        ((instanceEncodingFor admissible).encode g).length := by
  simp only [check, mixed, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at accepted
  have width := accepted.1.1.1
  have budget := listEncodingSize_bound Rational.encodedLength p (answerCap ε g.val) accepted.1.2
  rw [← profileSize_eq]
  apply budget.trans
  let n := (Game.binaryEncoding.encode g.val).length + 1
  have count : g.val.players.length + 1 ≤ n :=
    Nat.add_le_add_right g.val.players_le_encoding 1
  have positive : 1 ≤ n := by simp [n]
  let scale := ε.denominator + 1
  have scalePos : 1 ≤ scale := by simp [scale]
  have cap : answerCap ε g.val ≤ 256 * scale * n^2 := by
    change 256 * scale * (g.val.players.length + 1) * (g.val.players.length + 1) ≤ 256 * scale * n^2
    rw [Nat.mul_assoc, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul count count)
  have extra : 3 ≤ 3 * scale * n^2 := by
    have first := Nat.mul_le_mul_left 3 scalePos
    have second := Nat.one_le_pow 2 n positive
    simpa only [Nat.mul_one] using Nat.mul_le_mul first second
  have cap' : 3 + answerCap ε g.val ≤ 259 * scale * n^2 := by
    have bound := Nat.add_le_add extra cap
    rw [← Nat.add_mul, ← Nat.add_mul] at bound
    exact bound
  have total := Nat.mul_le_mul (width.trans_le (by omega : g.val.players.length ≤ n)) cap'
  have one : 1 ≤ scale * n^3 := Nat.mul_pos scalePos (Nat.pow_pos positive)
  change 1 + p.length * (3 + answerCap ε g.val) ≤ 260 * scale * n^3
  calc
    _ ≤ scale * n^3 + n * (259 * scale * n^2) := Nat.add_le_add one total
    _ = _ := by ring

def problemFor (kind : Equilibrium) (ε : Rational) (admissible : Game → Prop) : Problem where
  Instance := {g : Game // admissible g}
  Answer := Profile
  encoding := instanceEncodingFor admissible
  answerEncoding := profileEncoding
  IsSolution g p := check kind ε g.val p = true
  answerBound := ⟨260 * (ε.denominator + 1), 3⟩
  answer_length_le := answer_length kind ε admissible

def nashProblem (ε : Rational) : Problem := problemFor .nash ε WellFormed

def wellSupportedProblem (ε : Rational) : Problem := problemFor .wellSupported ε WellFormed

end TFNP.GraphicalGame
