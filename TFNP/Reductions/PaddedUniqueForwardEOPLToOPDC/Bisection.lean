import TFNP.Problems.PaddedUniqueForwardEOPL
import TFNP.Problems.OPDC

/-!
# Bisection of a padded forward line

Each block of Boolean grid coordinates guesses the first vertex of the
second half of a potential interval. Valid guesses select the second
half. Every other guess selects a copy of the first half, whose last
vertex determines the direction toward its successor.

## References

Fearnley, Gordon, Mehta and Savani, Appendix C.2–C.4 of
[Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer)

structure Interval where
  first : Bits
  low : Nat
  span : Nat
  deriving Repr, DecidableEq, BinaryEncoding

def whole (x : Instance) : Interval := ⟨x.successor.zero, 0, x.lastValue + 1⟩

def Interval.half (interval : Interval) : Nat := interval.span / 2

def Interval.midpoint (interval : Interval) : Nat := interval.low + interval.half

def Interval.guessesMidpoint (x : Instance) (interval : Interval) (guess : Bits) : Bool :=
  guess.length == x.successor.inputWidth && x.active guess && x.value guess == interval.midpoint

def Interval.child (x : Instance) (interval : Interval) (guess : Bits) : Interval :=
  if interval.guessesMidpoint x guess then ⟨guess, interval.midpoint, interval.half⟩
  else ⟨interval.first, interval.low, interval.half⟩

structure Interval.Fits (x : Instance) (interval : Interval) (depth : Nat) : Prop where
  width : interval.first.length = x.successor.inputWidth
  active : x.active interval.first = true
  startValue : x.value interval.first = interval.low
  span : interval.span = 2 ^ depth
  upper : interval.low + interval.span ≤ x.lastValue + 1

theorem whole_fits {x : Instance} (valid : x.valid = true) : (whole x).Fits x x.potential.outputWidth := by
  have flags := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at flags
  have width : x.successor.zero.length = x.successor.inputWidth := by simp [BooleanCircuit.zero, BooleanCircuit.inputWidth]
  refine ⟨width, flags.1.2, flags.2, ?_, ?_⟩
  · change x.lastValue + 1 = 2 ^ x.potential.outputWidth
    rw [Instance.lastValue_eq]
    have positive := Nat.two_pow_pos x.potential.outputWidth
    omega
  · simp [whole]

theorem Interval.Fits.half_span {x : Instance} {interval : Interval} {depth : Nat}
    (fits : interval.Fits x (depth + 1)) : interval.half = 2 ^ depth := by
  simp [Interval.half, fits.span, Nat.pow_succ]

theorem Interval.Fits.child {x : Instance} {interval : Interval} {depth : Nat}
    (fits : interval.Fits x (depth + 1)) (guess : Bits) : (interval.child x guess).Fits x depth := by
  have half := fits.half_span
  have full := fits.span
  rw [Nat.pow_succ, ← half] at full
  by_cases second : interval.guessesMidpoint x guess = true
  · have good := second
    simp only [Interval.guessesMidpoint, Bool.and_eq_true, beq_iff_eq] at good
    simp only [Interval.child, second, ↓reduceIte]
    refine ⟨good.1.1, good.1.2, good.2, half, ?_⟩
    have top := fits.upper
    change interval.low + interval.half + interval.half ≤ _
    omega
  · simp only [Interval.child, second]
    refine ⟨fits.width, fits.active, fits.startValue, half, ?_⟩
    have top := fits.upper
    change interval.low + interval.half ≤ _
    omega

structure Walk where
  decoded : Bits
  targets : List Bits
  broken : Option Answer
  deriving Repr, DecidableEq, BinaryEncoding

/-- The guesses are in decreasing order of interval size. -/
def walk (x : Instance) (interval : Interval) : List Bits → Walk
  | [] => ⟨interval.first, [], none⟩
  | guess :: more =>
    let rest := walk x (interval.child x guess) more
    let decision :=
      if interval.guessesMidpoint x guess then (guess, rest.broken)
      else if x.value rest.decoded + 1 == interval.midpoint then
        if x.follows rest.decoded then (x.successor.eval rest.decoded, rest.broken)
        else (guess, some (.lastOrBadStep rest.decoded))
      else (x.successor.zero, rest.broken)
    ⟨rest.decoded, decision.1 :: rest.targets, decision.2⟩

theorem walk_decoded {x : Instance} {interval : Interval} {guesses : List Bits}
    (fits : interval.Fits x guesses.length) :
    let vertex := (walk x interval guesses).decoded
    vertex.length = x.successor.inputWidth ∧ x.active vertex = true ∧
      interval.low ≤ x.value vertex ∧ x.value vertex < interval.low + interval.span := by
  induction guesses generalizing interval with
  | nil =>
    have size : interval.span = 1 := fits.span
    refine ⟨fits.width, fits.active, ?_, ?_⟩
    · simp only [walk, fits.startValue, le_refl]
    · simp [walk, fits.startValue, size]
  | cons guess more ih =>
    have child := ih (fits.child guess)
    have half := fits.half_span
    have full := fits.span
    change interval.span = 2 ^ (more.length + 1) at full
    rw [Nat.pow_succ, ← half] at full
    have within : interval.low ≤ (interval.child x guess).low ∧
        (interval.child x guess).low + (interval.child x guess).span ≤ interval.low + interval.span := by
      by_cases second : interval.guessesMidpoint x guess = true <;>
        simp only [Interval.child, second, Bool.false_eq_true, ↓reduceIte, Interval.midpoint] <;> omega
    exact ⟨child.1, child.2.1, within.1.trans child.2.2.1, child.2.2.2.trans_le within.2⟩

theorem walk_broken {x : Instance} {interval : Interval} {guesses : List Bits}
    (valid : x.valid = true) (fits : interval.Fits x guesses.length) {answer : Answer}
    (broken : (walk x interval guesses).broken = some answer) : PaddedUniqueForwardEOPL.IsSolution x answer := by
  induction guesses generalizing interval with
  | nil => contradiction
  | cons guess more ih =>
    have decoded := walk_decoded (fits.child guess)
    simp only [walk] at broken
    split at broken
    · exact ih (fits.child guess) broken
    · split at broken
      · split at broken
        · exact ih (fits.child guess) broken
        · rename_i _ _ follows
          have equal := Option.some.inj broken
          subst answer
          have failed : x.follows (walk x (interval.child x guess) more).decoded = false := Bool.eq_false_iff.mpr follows
          simp [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, valid, decoded.1, decoded.2.1, failed]
      · exact ih (fits.child guess) broken

theorem quiet_child {x : Instance} {interval : Interval} {guess : Bits} {more : List Bits}
    (quiet : (walk x interval (guess :: more)).broken = none) :
    (walk x (interval.child x guess) more).broken = none := by
  simp only [walk] at quiet
  split at quiet
  · exact quiet
  · split at quiet
    · split at quiet
      · exact quiet
      · contradiction
    · exact quiet

theorem walk_targets_cons (x : Instance) (interval : Interval) (guess : Bits) (more : List Bits) :
    (walk x interval (guess :: more)).targets = (walk x interval (guess :: more)).targets.headD [] ::
      (walk x (interval.child x guess) more).targets := rfl

private theorem successor_width {x : Instance} (valid : x.valid = true) (v : Bits) :
    (x.successor.eval v).length = x.successor.inputWidth := by
  simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact (BooleanCircuit.eval_length x.successor v).trans valid.1.1.1.1.1.1.1.2.symm

theorem walk_terminal {x : Instance} {interval : Interval} {guesses : List Bits}
    (valid : x.valid = true) (fits : interval.Fits x guesses.length)
    (quiet : (walk x interval guesses).broken = none) (fixed : (walk x interval guesses).targets = guesses) :
    x.value (walk x interval guesses).decoded + 1 = interval.low + interval.span := by
  induction guesses generalizing interval with
  | nil =>
    have unit : interval.span = 1 := fits.span
    simp [walk, fits.startValue, unit]
  | cons guess more ih =>
    let child := interval.child x guess
    let lower := walk x child more
    have lowerFixed : lower.targets = more := congrArg List.tail fixed
    have lowerEnd : x.value lower.decoded + 1 = child.low + child.span :=
      ih (fits.child guess) (quiet_child quiet) lowerFixed
    have half := fits.half_span
    have full := fits.span
    change interval.span = 2 ^ (more.length + 1) at full
    rw [Nat.pow_succ, ← half] at full
    change x.value lower.decoded + 1 = interval.low + interval.span
    by_cases second : interval.guessesMidpoint x guess = true
    · have upperEnd : child.low + child.span = interval.low + interval.span := by
        simp only [child, Interval.child, second, ↓reduceIte, Interval.midpoint]
        omega
      exact lowerEnd.trans upperEnd
    · have atSplit : x.value lower.decoded + 1 = interval.midpoint := by
        simpa [child, Interval.child, second, Interval.midpoint] using lowerEnd
      have read : walk x (interval.child x guess) more = lower := rfl
      have good : x.follows lower.decoded = true := by
        by_contra failed
        simp [walk, read, second, atSplit, failed] at quiet
      have head : x.successor.eval lower.decoded = guess := by
        have eq := congrArg List.head? fixed
        simpa [walk, read, second, atSplit, good] using eq
      have follow := good
      simp only [Instance.follows, Bool.and_eq_true, beq_iff_eq] at follow
      have rightHalf : interval.guessesMidpoint x guess = true := by
        simp [Interval.guessesMidpoint, ← head, successor_width valid, follow.1, follow.2, atSplit]
      contradiction

theorem walk_target_midpoint {x : Instance} {interval : Interval} {guess : Bits} {more : List Bits}
    (valid : x.valid = true) (fits : interval.Fits x (more.length + 1))
    (quiet : (walk x interval (guess :: more)).broken = none)
    (fixed : (walk x (interval.child x guess) more).targets = more) :
    let target := (walk x interval (guess :: more)).targets.headD []
    target.length = x.successor.inputWidth ∧ x.active target = true ∧ x.value target = interval.midpoint := by
  by_cases second : interval.guessesMidpoint x guess = true
  · have info := second
    simp only [Interval.guessesMidpoint, Bool.and_eq_true, beq_iff_eq] at info
    simpa [walk, second] using And.intro info.1.1 (And.intro info.1.2 info.2)
  · let lower := walk x (interval.child x guess) more
    have atSplit : x.value lower.decoded + 1 = interval.midpoint := by
      simpa [lower, Interval.child, second, Interval.midpoint] using
        (walk_terminal valid (fits.child guess) (quiet_child quiet) fixed)
    have read : walk x (interval.child x guess) more = lower := rfl
    have good : x.follows lower.decoded = true := by
      by_contra failed
      simp [walk, read, second, atSplit, failed] at quiet
    have follow := good
    simp only [Instance.follows, Bool.and_eq_true, beq_iff_eq] at follow
    simp [walk, read, second, atSplit, good, successor_width valid, follow.1, follow.2]

/-- Competing target bits in a single block certify two active midpoint vertices. -/
theorem walk_midpoint_collision {x : Instance} {interval : Interval} {p q : Bits} {left right : List Bits}
    (valid : x.valid = true) (leftFits : interval.Fits x (left.length + 1))
    (rightFits : interval.Fits x (right.length + 1))
    (leftQuiet : (walk x interval (p :: left)).broken = none)
    (rightQuiet : (walk x interval (q :: right)).broken = none)
    (leftFixed : (walk x (interval.child x p) left).targets = left)
    (rightFixed : (walk x (interval.child x q) right).targets = right)
    (different : (walk x interval (p :: left)).targets.headD [] ≠ (walk x interval (q :: right)).targets.headD []) :
    PaddedUniqueForwardEOPL.IsSolution x (.duplicate ((walk x interval (p :: left)).targets.headD [])
      ((walk x interval (q :: right)).targets.headD [])) := by
  obtain ⟨pWidth, pActive, pValue⟩ := walk_target_midpoint valid leftFits leftQuiet leftFixed
  obtain ⟨qWidth, qActive, qValue⟩ := walk_target_midpoint valid rightFits rightQuiet rightFixed
  simp only [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨valid, pWidth⟩, qWidth⟩, pActive⟩, qActive⟩, different⟩, pValue.trans qValue.symm⟩

theorem whole_fixedPoint {x : Instance} {guesses : List Bits} (valid : x.valid = true)
    (count : guesses.length = x.potential.outputWidth) (fixed : (walk x (whole x) guesses).targets = guesses) :
    PaddedUniqueForwardEOPL.IsSolution x ((walk x (whole x) guesses).broken.getD
      (.lastOrBadStep (walk x (whole x) guesses).decoded)) := by
  have fits : (whole x).Fits x guesses.length := count.symm ▸ whole_fits valid
  cases answer : (walk x (whole x) guesses).broken with
  | some a => simpa only [Option.getD_some, answer] using walk_broken valid fits answer
  | none =>
    have last := walk_terminal valid fits answer fixed
    have decoded := walk_decoded fits
    rw [show (whole x).low = 0 from rfl, Nat.zero_add] at last
    change x.value (walk x (whole x) guesses).decoded + 1 = x.lastValue + 1 at last
    have atEnd := Nat.succ.inj last
    simp [PaddedUniqueForwardEOPL.IsSolution, PaddedUniqueForwardEOPL.check, valid, decoded.1, decoded.2.1, atEnd]

end TFNP.PaddedLineBisection
