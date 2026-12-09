import TFNP.Reductions.LinearFixpointToEndOfLine.FlatDeterminant
import PTime.SourceFold
import PTime.SourceTheorem

/-!
# Capacity of a modular determinant fold

Entries in a round retain indices from the input axis list and have
magnitude below the supplied modulus. The same capacity proof applies
wherever the recurrence is compiled as a subroutine.
-/

namespace TFNP.LinearSystem

open PTime SourceMeasurement Number

def birdPositionSize : List Nat → Nat
  | [] => 1
  | x :: xs => 2 + natBits x + birdPositionSize xs

def birdCellSize (x : Cell) : Nat := 5 + natBits x.1 + natBits x.2.1 + intBits x.2.2

def birdTableSize : List Cell → Nat
  | [] => 1
  | x :: xs => 1 + birdCellSize x + birdTableSize xs

private theorem signedMod_width (m : Nat) (x : Int) :
    intBits (signedMod m x) ≤ natBits m + 1 := by
  let n := x.natAbs % (m + 1)
  have small : n ≤ m := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos m))
  have magnitude : natBits n ≤ natBits m :=
    BinaryNat.bitLength_mono (by simpa only [BinaryNat.toNat_ofNat] using small)
  have positive : intBits (Int.ofNat n) = natBits n + 1 := by
    change (BinaryInt.ofNat (BinaryNat.ofNat n)).bitLength = _
    rw [BinaryInt.ofNat_length]
    rfl
  have negative : intBits (-Int.ofNat n) = intBits (Int.ofNat n) := by
    have rep : BinaryInt.ofInt (-Int.ofNat n) = (BinaryInt.ofInt (Int.ofNat n)).neg :=
      BinaryInt.toInt_injective (by simp)
    exact congrArg BinaryInt.bitLength rep |>.trans (BinaryInt.neg_length _)
  change intBits (if x < 0 then -Int.ofNat n else Int.ofNat n) ≤ _
  split
  · rw [negative, positive]
    exact Nat.add_le_add_right magnitude _
  · rw [positive]
    exact Nat.add_le_add_right magnitude _

private theorem posLength (xs : List Nat) : xs.length ≤ birdPositionSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change xs.length + 1 ≤ 2 + natBits x + birdPositionSize xs
    omega

private theorem posWidth (xs : List Nat) (x : Nat) (h : x ∈ xs) : natBits x ≤ birdPositionSize xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    change natBits x ≤ 2 + natBits y + birdPositionSize ys
    rcases List.mem_cons.mp h with same | inTail
    · subst y
      omega
    · have fits := ih inTail
      omega

private theorem cellsSize_le (xs : List Cell) (bound : Nat) (h : ∀ x ∈ xs, birdCellSize x ≤ bound) :
    birdTableSize xs ≤ 1 + xs.length * (bound + 1) := by
  induction xs with
  | nil => change 1 ≤ _; simp
  | cons x xs ih =>
    rw [birdTableSize, List.length_cons, Nat.add_mul, Nat.one_mul]
    have head := h x List.mem_cons_self
    have tail := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

private theorem flatBirdStep_length (positions : List Nat) (m : Nat) (source before : List Cell) :
    (flatBirdStep positions m source before).length = positions.length * positions.length := by
  let row := fun i => positions.map fun j =>
    (i, j, signedMod m (-sumDiagonal positions i before * lookupCell source i j +
      sumProducts positions i j source before))
  change (positions.flatMap row).length = _
  have rows_length (rows : List Nat) : (rows.flatMap row).length = rows.length * positions.length := by
    induction rows with
    | nil => simp
    | cons i rest ih =>
      simp [List.flatMap_cons, row, Nat.add_mul, Nat.add_comm]
  exact rows_length _

private theorem flatBirdStep_size (positions : List Nat) (m : Nat) (source before : List Cell)
    (cap : Nat) (posCap : birdPositionSize positions ≤ cap) (modCap : natBits m ≤ cap)
    (lenCap : positions.length ≤ cap) :
    birdTableSize (flatBirdStep positions m source before) ≤ 8 * (cap + 1)^3 := by
  let table := flatBirdStep positions m source before
  have small : ∀ cell ∈ table, birdCellSize cell ≤ 3 * cap + 6 := by
    intro cell member
    unfold table flatBirdStep at member
    obtain ⟨i, hi, entries⟩ := List.mem_flatMap.mp member
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp entries
    have iFits := (posWidth positions i hi).trans posCap
    have jFits := (posWidth positions j hj).trans posCap
    let value := -sumDiagonal positions i before * lookupCell source i j + sumProducts positions i j source before
    have vFits := (signedMod_width m value).trans (Nat.add_le_add_right modCap 1)
    unfold birdCellSize
    change 5 + natBits i + natBits j + intBits (signedMod m value) ≤ 3 * cap + 6
    omega
  refine (cellsSize_le table (3 * cap + 6) small).trans ?_
  have lens : table.length ≤ (cap + 1) * (cap + 1) := by
    have h := lenCap.trans (Nat.le_succ _)
    exact (flatBirdStep_length ..).le.trans (Nat.mul_le_mul h h)
  have b : 3 * cap + 6 + 1 ≤ 7 * (cap + 1) := by omega
  have outer := Nat.mul_le_mul lens b
  have cubePos : 1 ≤ (cap+1)^3 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  rw [show (cap + 1) * (cap + 1) * (7 * (cap + 1)) = 7 * (cap + 1)^3 by
    rw [pow_succ, pow_succ, pow_one]
    ac_rfl] at outer
  omega

abbrev BirdLoopState := List Nat × Nat × List Cell × List Cell × List Unit

/-- Local equations connecting a compiler fold model to the modular matrix
recurrence and the sizes of its packed inputs. -/
structure BirdFoldModel (model : SourceFold.Model BirdLoopState Unit (List Cell)) : Prop where
  accumulator : ∀ state, model.accumulator state = state.2.2.2.1
  next : ∀ state head tail, model.advance state head tail =
    (state.1, state.2.1, state.2.2.1, flatBirdStep state.1 state.2.1 state.2.2.1 state.2.2.2.1, tail)
  accumulatorSize : ∀ table, model.accumulatorSize table = birdTableSize table
  inputPositions : ∀ state, birdPositionSize state.1 ≤ model.inputSize state
  inputModulus : ∀ state, natBits state.2.1 ≤ model.inputSize state
  inputTable : ∀ state, birdTableSize state.2.2.2.1 ≤ model.inputSize state

def birdFoldInvariant (model : SourceFold.Model BirdLoopState Unit (List Cell))
    (input state : BirdLoopState) : Prop :=
  state.1 = input.1 ∧ state.2.1 = input.2.1 ∧
    birdTableSize state.2.2.2.1 ≤ 8 * (model.inputSize input + 1)^3

theorem birdFoldCapacity (model : SourceFold.Model BirdLoopState Unit (List Cell))
    (endpoint : BirdLoopState → List Cell) (layout : BirdFoldModel model) :
    SourceFold.Budget endpoint model (birdFoldInvariant model) ⟨8,3⟩ := by
  constructor
  · intro input
    refine ⟨rfl, rfl, (layout.inputTable input).trans ?_⟩
    have h : model.inputSize input ≤ (model.inputSize input + 1)^3 := by
      calc
        model.inputSize input ≤ (model.inputSize input + 1)^1 := by simp
        _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
    omega
  · intro input state head tail invariant _
    rw [layout.next]
    obtain ⟨positions, modulus, _⟩ := invariant
    change state.1 = input.1 ∧ state.2.1 = input.2.1 ∧
      birdTableSize (flatBirdStep state.1 state.2.1 state.2.2.1 state.2.2.2.1) ≤ _
    refine ⟨positions, modulus, ?_⟩
    rw [positions, modulus]
    exact flatBirdStep_size _ _ _ _ _ (layout.inputPositions input) (layout.inputModulus input)
      ((posLength input.1).trans (layout.inputPositions input))
  · intro input state invariant
    rw [layout.accumulator, layout.accumulatorSize]
    exact invariant.2.2

end TFNP.LinearSystem
