import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantCapacity
import PTime.Compile

/-! # Evaluate several matrices with a common dimension and modulus -/

namespace TFNP.LinearSystem

def determinantBatchTick (modulus : Nat) (axes : List Unit) (before : List Int)
    (matrix : MatrixTable Int) : List Int :=
  before ++ [flatDeterminant (modulus,axes,matrix)]

def determinantBatch (input : Nat × List Unit × List (MatrixTable Int)) : List Int :=
  let (modulus,axes,matrices) := input
  matrices.foldl (determinantBatchTick modulus axes) []

theorem determinantBatch_append (modulus : Nat) (axes : List Unit)
    (before : List Int) (matrices : List (MatrixTable Int)) :
    matrices.foldl (determinantBatchTick modulus axes) before =
      before ++ matrices.map (fun matrix => flatDeterminant (modulus,axes,matrix)) := by
  induction matrices generalizing before with
  | nil => simp
  | cons mat rest ih =>
    rw [List.foldl_cons,ih,determinantBatchTick,List.map_cons,List.append_assoc]
    rfl

theorem determinantBatch_eq (modulus : Nat) (axes : List Unit) (matrices : List (MatrixTable Int)) :
    determinantBatch (modulus,axes,matrices) = matrices.map (fun matrix => flatDeterminant (modulus,axes,matrix)) := by
  rw [determinantBatch,determinantBatch_append,List.nil_append]

set_option ptime.aara.maxSizeDegree 2
ptime_source_fold_profile determinantBatch for certifiedDeterminantBatch at flatTick as matrixBatch
ptime_source_fold_profile determinantBatch for certifiedDeterminantBatch at determinantBatchTick as determinantCollection

open PTime SourceMeasurement Number

private def encodedPositions (xs : List Nat) : Nat :=
  (certifiedDeterminantBatch_graph.sourceFold.type8.value xs).size

private def encodedCell (x : Cell) : Nat :=
  (certifiedDeterminantBatch_graph.sourceFold.type12.value x).size

private theorem positionSize_eq (xs : List Nat) : encodedPositions xs = birdPositionSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + ((1 + natBits x) + (encodedPositions xs + 0)) = 2 + natBits x + birdPositionSize xs
    omega

private theorem cellSize_eq (x : Cell) : encodedCell x = birdCellSize x := by
  rcases x with ⟨i,j,a⟩
  change 1 + ((1 + natBits i) + ((1 + ((1 + natBits j) + ((1 + intBits a) + 0))) + 0)) =
    5 + natBits i + natBits j + intBits a
  omega

private theorem tableSize_eq (xs : List Cell) : matrixBatch.accumulatorSize xs = birdTableSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + (encodedCell x + (matrixBatch.accumulatorSize xs + 0)) =
      1 + birdCellSize x + birdTableSize xs
    rw [cellSize_eq, ih]
    omega

private theorem pivotDetLayout : BirdFoldModel matrixBatch := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, tableSize_eq, ?_, matrixBatch_arg2_bits_le, ?_⟩
  · intro input
    change birdPositionSize input.1 ≤ encodedPositions input.1 + (_ + (_ + (_ + (_ + 0))))
    rw [positionSize_eq]
    omega
  · intro input
    change birdTableSize input.2.2.2.1 ≤
      encodedPositions input.1 + ((1 + natBits input.2.1) +
        (matrixBatch.accumulatorSize input.2.2.1 + (matrixBatch.accumulatorSize input.2.2.2.1 + (_ + 0))))
    rw [tableSize_eq, tableSize_eq]
    omega

private theorem pivotDetCapacity : SourceFold.Budget matrixBatch_fold matrixBatch
    (birdFoldInvariant matrixBatch) ⟨8,3⟩ :=
  birdFoldCapacity matrixBatch matrixBatch_fold pivotDetLayout

ptime_source_fold_bound determinantBatch using pivotDetCapacity

private def intListSize : List Int → Nat
  | [] => 1
  | x :: xs => 2 + intBits x + intListSize xs

private theorem intListSize_encoded (xs : List Int) :
    determinantCollection.accumulatorSize xs = intListSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + ((1 + intBits x) + (determinantCollection.accumulatorSize xs + 0)) = _
    rw [ih, intListSize]
    omega

private theorem intListSize_length (xs : List Int) : xs.length ≤ intListSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, intListSize]
    omega

private theorem intListSize_field (xs : List Int) (x : Int) (present : x ∈ xs) :
    intBits x ≤ intListSize xs := by
  induction xs with
  | nil => cases present
  | cons y ys ih =>
    rw [intListSize]
    rcases List.mem_cons.mp present with rfl | rest
    · omega
    · have h := ih rest
      omega

private theorem intListSize_bound (xs : List Int) (width : Nat) (bounded : ∀ x ∈ xs, intBits x ≤ width) :
    intListSize xs ≤ 1 + xs.length * (2+width) := by
  induction xs with
  | nil => simp [intListSize]
  | cons x xs ih =>
    have head := bounded x (List.mem_cons_self ..)
    have tail := ih (fun t h => bounded t (List.mem_cons_of_mem _ h))
    rw [intListSize, List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem intBits_magnitude (value : Int) (bound : Nat) (small : value.natAbs ≤ bound) :
    intBits value ≤ natBits bound + 1 := by
  have shape : intBits value = natBits value.natAbs + 1 := by
    cases value with
    | ofNat n =>
      change (BinaryInt.ofNat (BinaryNat.ofNat n)).bitLength = _
      rw [BinaryInt.ofNat_length]
      rfl
    | negSucc n =>
      have identity : (Int.negSucc n) = -Int.ofNat (n+1) := rfl
      have absPos : (Int.ofNat (n+1)).natAbs = n+1 := rfl
      rw [identity, Int.natAbs_neg, absPos]
      have encoded : BinaryInt.ofInt (-Int.ofNat (n+1)) = (BinaryInt.ofInt (Int.ofNat (n+1))).neg :=
        BinaryInt.toInt_injective (by simp)
      unfold intBits
      rw [encoded, BinaryInt.neg_length]
      change (BinaryInt.ofNat (BinaryNat.ofNat (n+1))).bitLength = _
      rw [BinaryInt.ofNat_length]
      rfl
  have magnitude : natBits value.natAbs ≤ natBits bound :=
    BinaryNat.bitLength_mono (by simpa only [BinaryNat.toNat_ofNat] using small)
  rw [shape]
  exact Nat.add_le_add_right magnitude _

private theorem symmetricResidue_magnitude (modulus : Nat) (value : Int) :
    (symmetricResidue modulus value).natAbs ≤ modulus := by
  let m : Int := Int.ofNat (modulus+1)
  let r := value % m
  have pos : 0 < m := by simp [m]
  have lo : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have hi : r < m := Int.emod_lt_of_pos _ pos
  have mEq : m = (modulus : Int)+1 := by
    change (↑(modulus+1) : Int) = _
    exact Int.natCast_add modulus 1
  change (if 2*r ≤ m then r else r-m).natAbs ≤ modulus
  split
  · have absolute : (r.natAbs : Int) = r := Int.natAbs_of_nonneg lo
    omega
  · rename_i high
    have negative : r-m ≤ 0 := by omega
    have absolute : ((r-m).natAbs : Int) = -(r-m) := Int.ofNat_natAbs_of_nonpos negative
    omega

private theorem determinantList_inputAcc (input : determinantCollection_state) :
    intListSize input.2.2.1 ≤ determinantCollection.inputSize input := by
  rw [← intListSize_encoded]
  change _ ≤ (1+natBits input.1) + (_ + (determinantCollection.accumulatorSize input.2.2.1 + (_+0)))
  omega

private def determinantCollectionInvariant (input state : determinantCollection_state) : Prop :=
  state.1 = input.1 ∧
  state.2.2.1.length + state.2.2.2.length ≤ input.2.2.1.length+input.2.2.2.length ∧
  ∀ x ∈ state.2.2.1, intBits x ≤ determinantCollection.inputSize input+1

private theorem collectionCapacity : SourceFold.Budget determinantCollection_fold determinantCollection
    determinantCollectionInvariant ⟨8,2⟩ := by
  constructor
  · intro input
    refine ⟨rfl, le_rfl, fun value present => ?_⟩
    exact (intListSize_field _ _ present).trans ((determinantList_inputAcc input).trans (Nat.le_succ _))
  · intro input state head tail good remaining
    have same : state.2.2.2 = head :: tail := remaining
    let result := determinantBatchTick state.1 state.2.1 state.2.2.1 head
    change state.1 = input.1 ∧ result.length+tail.length ≤ _ ∧ ∀ x ∈ result, _
    refine ⟨good.1, ?_, ?_⟩
    · have old := good.2.1
      rw [same,List.length_cons] at old
      simp only [result,determinantBatchTick,List.length_append,List.length_singleton]
      omega
    · intro x present
      simp only [result,determinantBatchTick,List.mem_append,List.mem_singleton] at present
      rcases present with old | rfl
      · exact good.2.2 _ old
      · have bound : (flatDeterminant (state.1,state.2.1,head)).natAbs ≤ state.1 := by
          unfold flatDeterminant
          exact symmetricResidue_magnitude _ _
        have modulusBits : natBits state.1 ≤ determinantCollection.inputSize input := by
          rw [good.1]
          exact determinantCollection_arg1_bits_le input
        exact (intBits_magnitude _ _ bound).trans (Nat.add_le_add_right modulusBits _)
  · intro input state good
    let N := determinantCollection.inputSize input
    change determinantCollection.accumulatorSize state.2.2.1 ≤ 8*(N+1)^2
    rw [intListSize_encoded]
    have prior := (intListSize_length input.2.2.1).trans (determinantList_inputAcc input)
    have matrices : input.2.2.2.length ≤ N := determinantCollection_remaining_length_le input
    have count := good.2.1
    have length : state.2.2.1.length ≤ 2*(N+1) := by omega
    have width : 2+(N+1) ≤ 3*(N+1) := by omega
    have bounds := intListSize_bound _ (N+1) good.2.2
    have product := Nat.mul_le_mul length width
    rw [show (2*(N+1))*(3*(N+1)) = 6*(N+1)^2 by ring] at product
    have positive := Nat.one_le_pow 2 (N+1) (Nat.succ_pos N)
    omega

ptime_source_fold_bound determinantBatch using collectionCapacity
ptime_compile determinantBatch as certifiedDeterminantBatch

end TFNP.LinearSystem
