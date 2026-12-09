import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.DirectionProgram

/-! # Bounded passes for the bisection direction program -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance)

/-- Re-encode the recursive state within the widths provided by the input circuits. -/
def boundedChild (x : Instance) (interval : Interval) (guess : Bits) : Interval :=
  let next := interval.child x guess
  let capacity := x.lastValue + 1
  ⟨next.first.take x.successor.inputWidth, next.low % capacity, next.span % capacity⟩

theorem boundedChild_widths (x : Instance) (interval : Interval) (guess : Bits) :
    let next := boundedChild x interval guess
    next.first.length ≤ x.successor.inputWidth ∧ next.low ≤ x.lastValue ∧ next.span ≤ x.lastValue := by
  refine ⟨List.length_take_le .., ?_, ?_⟩
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

theorem boundedChild_eq {x : Instance} {interval : Interval} {depth : Nat}
    (fit : interval.Fits x (depth + 1)) (guess : Bits) :
    boundedChild x interval guess = interval.child x guess := by
  have child := fit.child guess
  have pos : 0 < (interval.child x guess).span := by rw [child.span]; exact Nat.two_pow_pos _
  have low : (interval.child x guess).low < x.lastValue + 1 := by have := child.upper; omega
  have span : (interval.child x guess).span < x.lastValue + 1 := by
    rw [child.span]
    have size := fit.span
    rw [Nat.pow_succ] at size
    have top := fit.upper
    have positive := Nat.two_pow_pos depth
    omega
  cases h : interval.child x guess with
  | mk first start length =>
    simp only [h] at child low span
    simp [boundedChild, h, ← child.width, Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt span]

def leafVertex (x : Instance) (interval : Interval) : List Bits → Bits
  | [] => interval.first.take x.successor.inputWidth
  | guess :: more => leafVertex x (boundedChild x interval guess) more

theorem leafVertex_width (x : Instance) (interval : Interval) (guesses : List Bits) :
    (leafVertex x interval guesses).length ≤ x.successor.inputWidth := by
  induction guesses generalizing interval with
  | nil => exact List.length_take_le ..
  | cons guess more ih => exact ih (boundedChild x interval guess)

theorem leafVertex_eq {x : Instance} {interval : Interval} {guesses : List Bits}
    (fit : interval.Fits x guesses.length) :
    leafVertex x interval guesses = (walk x interval guesses).decoded := by
  induction guesses generalizing interval with
  | nil => simp [leafVertex, walk, ← fit.width]
  | cons guess more ih =>
    rw [leafVertex, boundedChild_eq fit, ih (fit.child guess)]
    rfl

def blockTarget (x : Instance) (interval : Interval) (guess leaf : Bits) : Bits :=
  if interval.guessesMidpoint x guess then guess
  else if x.value leaf + 1 == interval.midpoint then
    if x.follows leaf then x.successor.eval leaf else guess
  else x.successor.zero

def fitBlock : Bits → Bits → Bits
  | [], _ => []
  | _ :: rest, target => target.headD false :: fitBlock rest target.tail

theorem fitBlock_length (guess target : Bits) : (fitBlock guess target).length = guess.length := by
  induction guess generalizing target with
  | nil => rfl
  | cons _ rest ih => simp [fitBlock, ih]

private theorem fitBlock_eq {guess target : Bits} (same : guess.length = target.length) :
    fitBlock guess target = target := by
  induction guess generalizing target with
  | nil => cases target <;> simp_all [fitBlock]
  | cons _ more ih =>
    cases target with
    | nil => simp at same
    | cons bit rest => simp [fitBlock, ih (Nat.succ.inj same)]

def scanTargets (x : Instance) (leaf : Bits) (interval : Interval) : List Bits → List Bits
  | [] => []
  | guess :: more =>
    fitBlock guess (blockTarget x interval guess leaf) ::
      scanTargets x leaf (boundedChild x interval guess) more

theorem scanTargets_widths (x : Instance) (leaf : Bits) (interval : Interval) (guesses : List Bits) :
    (scanTargets x leaf interval guesses).map List.length = guesses.map List.length := by
  induction guesses generalizing interval with
  | nil => rfl
  | cons guess more ih => simp [scanTargets, fitBlock_length, ih]

theorem scanTargets_eq {x : Instance} {interval : Interval} {guesses : List Bits}
    (valid : x.valid = true) (fit : interval.Fits x guesses.length)
    (sized : ∀ guess ∈ guesses, guess.length = x.successor.inputWidth) :
    scanTargets x (walk x interval guesses).decoded interval guesses = (walk x interval guesses).targets := by
  induction guesses generalizing interval with
  | nil => rfl
  | cons guess more ih =>
    let child := interval.child x guess
    let rest := walk x child more
    have leaf : (walk x interval (guess :: more)).decoded = rest.decoded := rfl
    rw [leaf, scanTargets, boundedChild_eq fit, ih (fit.child guess) (fun g hg => sized g (List.mem_cons_of_mem _ hg))]
    change _ :: rest.targets = _
    simp only [walk, blockTarget]
    change _ :: rest.targets = _ :: rest.targets
    congr 1
    have width := sized guess List.mem_cons_self
    have good := valid
    simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at good
    have output : (x.successor.eval rest.decoded).length = x.successor.inputWidth :=
      (BooleanCircuit.eval_length x.successor _).trans good.1.1.1.1.1.1.1.2.symm
    split <;> try split <;> try split
    · exact fitBlock_eq rfl
    · exact (fitBlock_eq (width.trans output.symm)).trans rfl
    · exact fitBlock_eq rfl
    · exact fitBlock_eq (width.trans (BooleanCircuit.zero_length x.successor).symm)

def boundedDirectionBits (input : Instance × Bits) : Bits :=
  let (x, bits) := input
  if x.valid then
    let guessed := guesses x bits
    let root := whole x
    let leaf := leafVertex x root guessed
    let target := (scanTargets x leaf root guessed).reverse.flatten
    (bits.zip target).flatMap fun (a, b) => toward a b
  else bits.flatMap fun _ => [false, false]

theorem boundedDirectionBits_eq {x : Instance} {bits : Bits}
    (width : bits.length = (inputAxes x).length) :
    boundedDirectionBits (x, bits) = directionBits (x, bits) := by
  by_cases valid : x.valid = true
  · have fit : (whole x).Fits x (guesses x bits).length := guesses_length x bits ▸ whole_fits valid
    simp only [boundedDirectionBits, directionBits, valid, ↓reduceIte, leafVertex_eq fit,
      scanTargets_eq valid fit (guesses_width width)]
  · simp [boundedDirectionBits, directionBits, valid]

end TFNP.PaddedLineBisection
