import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Bisection

/-! # The Boolean-grid direction program for line bisection -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance)

def inputAxes (x : Instance) : List Unit := x.potential.outputs.flatMap fun _ => x.successor.inputs

def outputAxes (x : Instance) : List Unit := (inputAxes x).flatMap fun _ => [(), ()]

def cubeBounds (x : Instance) : List Nat := (inputAxes x).map fun _ => 1

def blocks (width : Nat) : List Nat → Bits → List Bits
  | [], _ => []
  | _ :: slots, bits => bits.take width :: blocks width slots (bits.drop width)

def guesses (x : Instance) (bits : Bits) : List Bits :=
  (blocks x.successor.inputWidth x.potential.outputs bits).reverse

def toward (current target : Bool) : Bits := [current && !target, !current && target]

def towardDirection (current target : Bool) : OPDC.Direction :=
  if current == target then .stay else if current then .down else .up

theorem directionAt_toward_zip {current target : Bits} (same : current.length = target.length) (i : Nat) :
    OPDC.directionAt ((current.zip target).flatMap fun (a, b) => toward a b) i =
      towardDirection (current[i]?.getD false) (target[i]?.getD false) := by
  induction current generalizing target i with
  | nil =>
    have empty : target = [] := List.length_eq_zero_iff.mp same.symm
    subst target
    simp [OPDC.directionAt, towardDirection]
  | cons a current ih =>
    cases target with
    | nil => simp at same
    | cons b target =>
      cases i with
      | zero => cases a <;> cases b <;> simp [OPDC.directionAt, towardDirection, toward]
      | succ i =>
        have index : 2 * (i+1) = 2 * i + 2 := by omega
        simp only [OPDC.directionAt, List.zip_cons_cons, List.flatMap_cons, toward, List.cons_append,
          List.nil_append, index, List.getElem?_cons_succ]
        exact ih (Nat.succ.inj same) i

theorem fixedPrefix_toward_zip {current target : Bits} (same : current.length = target.length)
    (width : Nat) (fixed : OPDC.fixedPrefix ((current.zip target).flatMap fun (a, b) => toward a b) width = true) :
    current.take width = target.take width := by
  simp only [OPDC.fixedPrefix, List.all_eq_true, List.mem_range, directionAt_toward_zip same] at fixed
  apply List.ext_getElem
  · simp [List.length_take, same]
  · intro i currentIndex targetIndex
    have inWidth : i < width := by simp only [List.length_take] at currentIndex; omega
    have currentIn : i < current.length := by simp only [List.length_take] at currentIndex; omega
    have targetIn : i < target.length := same ▸ currentIn
    have stays := fixed i inWidth
    simp only [List.getElem?_eq_getElem currentIn, List.getElem?_eq_getElem targetIn, Option.getD_some] at stays
    rw [List.getElem_take, List.getElem_take]
    cases a : current[i] <;> cases b : target[i] <;> simp_all [towardDirection] <;> cases stays

def directionBits (input : Instance × Bits) : Bits :=
  let (x, bits) := input
  if x.valid then
    let inspected := walk x (whole x) (guesses x bits)
    let target := inspected.targets.reverse.flatten
    (bits.zip target).flatMap fun (a, b) => toward a b
  else bits.flatMap fun _ => [false, false]

theorem inputAxes_length (x : Instance) : (inputAxes x).length = x.potential.outputWidth * x.successor.inputWidth := by
  simp [inputAxes, BooleanCircuit.inputWidth, BooleanCircuit.outputWidth, List.length_flatMap, List.map_const', List.sum_replicate]

@[simp] theorem guesses_length (x : Instance) (bits : Bits) : (guesses x bits).length = x.potential.outputWidth := by
  have count (slots : List Nat) (bits : Bits) : (blocks x.successor.inputWidth slots bits).length = slots.length := by
    induction slots generalizing bits with
    | nil => rfl
    | cons _ slots ih => simp [blocks, ih]
  simp [guesses, count, BooleanCircuit.outputWidth]

theorem guesses_width {x : Instance} {bits : Bits} (width : bits.length = (inputAxes x).length) :
    ∀ block ∈ guesses x bits, block.length = x.successor.inputWidth := by
  have sized (slots : List Nat) (wires : Bits) (fits : wires.length = slots.length * x.successor.inputWidth) :
      ∀ block ∈ blocks x.successor.inputWidth slots wires, block.length = x.successor.inputWidth := by
    induction slots generalizing wires with
    | nil => simp [blocks]
    | cons slot slots ih =>
      have before : x.successor.inputWidth ≤ wires.length := by
        rw [fits, List.length_cons, Nat.succ_mul]
        omega
      have rest : (wires.drop x.successor.inputWidth).length = slots.length * x.successor.inputWidth := by
        simp [fits, Nat.succ_mul]
      intro block member
      rcases List.mem_cons.mp member with rfl | later
      · simp [List.length_take, min_eq_left before]
      · exact ih _ rest block later
  have shape := width.trans (inputAxes_length x)
  simpa only [guesses, List.mem_reverse] using sized x.potential.outputs bits shape

theorem guesses_reconstruct {x : Instance} {bits : Bits} (width : bits.length = (inputAxes x).length) :
    (guesses x bits).reverse.flatten = bits := by
  have flat (slots : List Nat) (wires : Bits) (fits : wires.length = slots.length * x.successor.inputWidth) :
      (blocks x.successor.inputWidth slots wires).flatten = wires := by
    induction slots generalizing wires with
    | nil => simp_all [blocks]
    | cons _ slots ih =>
      have rest : (wires.drop x.successor.inputWidth).length = slots.length * x.successor.inputWidth := by
        simp [fits, Nat.succ_mul]
      simp [blocks, ih _ rest]
  simpa [guesses] using flat x.potential.outputs bits (width.trans (inputAxes_length x))

theorem walk_targets {x : Instance} (valid : x.valid = true) (interval : Interval) (guesses : List Bits)
    (sized : ∀ guess ∈ guesses, guess.length = x.successor.inputWidth) :
    (walk x interval guesses).targets.length = guesses.length ∧
      ∀ target ∈ (walk x interval guesses).targets, target.length = x.successor.inputWidth := by
  induction guesses generalizing interval with
  | nil => simp [walk]
  | cons guess more ih =>
    obtain ⟨length, size⟩ := ih (interval.child x guess) (fun b member => sized b (List.mem_cons_of_mem _ member))
    let lower := walk x (interval.child x guess) more
    have shape := valid
    simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at shape
    have nextWidth : (x.successor.eval lower.decoded).length = x.successor.inputWidth :=
      (BooleanCircuit.eval_length x.successor _).trans shape.1.1.1.1.1.1.1.2.symm
    have first := sized guess List.mem_cons_self
    have zeroWidth : x.successor.zero.length = x.successor.inputWidth := by
      simp [BooleanCircuit.zero, BooleanCircuit.inputWidth]
    simp only [walk]
    split <;> try split <;> try split
    all_goals
      constructor
      · exact congrArg Nat.succ length
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | later
        · first | exact first | exact nextWidth | exact zeroWidth
        · exact size v later

private theorem validDirectionBits_length {x : Instance} {bits : Bits} (valid : x.valid = true)
    (width : bits.length = (inputAxes x).length) : (directionBits (x, bits)).length = (outputAxes x).length := by
  let result := walk x (whole x) (guesses x bits)
  have measured := walk_targets valid (whole x) (guesses x bits) (guesses_width width)
  have total (targets : List Bits) (sizes : ∀ b ∈ targets, b.length = x.successor.inputWidth) :
      targets.flatten.length = targets.length * x.successor.inputWidth := by
    induction targets with
    | nil => simp
    | cons target more ih =>
      rw [List.flatten_cons, List.length_append, sizes target List.mem_cons_self,
        ih (fun b hb => sizes b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.succ_mul, Nat.add_comm]
  have measure : result.targets.reverse.flatten.length = bits.length := by
    rw [total _ (fun b hb => measured.2 b (List.mem_reverse.mp hb)), List.length_reverse, measured.1,
      guesses_length, width, inputAxes_length]
  simp only [directionBits, valid, ↓reduceIte]
  change ((bits.zip result.targets.reverse.flatten).flatMap fun (a, b) => toward a b).length = _
  simp [outputAxes, toward, List.length_flatMap, List.map_const', List.sum_replicate, measure, width]

theorem directionBits_length {x : Instance} {bits : Bits}
    (width : bits.length = (inputAxes x).length) : (directionBits (x, bits)).length = (outputAxes x).length := by
  by_cases valid : x.valid = true
  · exact validDirectionBits_length valid width
  · simp [directionBits, valid, outputAxes, List.length_flatMap, List.map_const', List.sum_replicate, width]

end TFNP.PaddedLineBisection
