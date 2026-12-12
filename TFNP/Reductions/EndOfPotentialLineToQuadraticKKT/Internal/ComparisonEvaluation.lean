import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockEvaluation

/-! # Accumulated offsets in the minimum and maximum blocks -/

namespace TFNP.QuadraticKKT.Backpropagation

def compareOp (largest : Bool) (a b : Rat) : Rat :=
  if largest then max a b else min a b

private def compareGates (largest : Bool) (a b base : Nat) : List AffineGate :=
  if largest then maximumGates a b base else minimumGates a b base

def compareBlock (largest : Bool) (base first : Nat) (rest : List Nat) : ClippedBlock :=
  if largest then maxBlock base first rest else minBlock base first rest

private theorem compareBlock_nil (largest : Bool) (base first : Nat) :
    compareBlock largest base first [] = ⟨[],base,first⟩ := by
  cases largest <;> rfl

private theorem compareBlock_cons (largest : Bool) (base first second : Nat) (rest : List Nat) :
    compareBlock largest base first (second::rest) =
      let later := compareBlock largest (base+2) (base+1) rest
      ⟨compareGates largest first second base ++ later.gates,later.next,later.output⟩ := by
  cases largest <;> rfl

private theorem compareGates_length (largest : Bool) (a b base : Nat) :
    (compareGates largest a b base).length = 2 := by
  cases largest <;> rfl

theorem compareBlock_length (largest : Bool) (base first : Nat) (rest : List Nat) :
    (compareBlock largest base first rest).gates.length = 2*rest.length := by
  induction rest generalizing base first with
  | nil => simp [compareBlock_nil]
  | cons second rest ih =>
    rw [compareBlock_cons]
    simp only [List.length_append,compareGates_length,ih,List.length_cons]
    omega

theorem compareBlock_next (largest : Bool) (base first : Nat) (rest : List Nat) :
    (compareBlock largest base first rest).next = base+2*rest.length := by
  induction rest generalizing base first with
  | nil => simp [compareBlock_nil]
  | cons second rest ih =>
    rw [compareBlock_cons]
    simp only [ih,List.length_cons]
    omega

theorem compareBlock_output_lt (largest : Bool) (base first : Nat) (rest : List Nat)
    (firstEarlier : first < base) :
    (compareBlock largest base first rest).output < (compareBlock largest base first rest).next := by
  induction rest generalizing base first with
  | nil => simpa only [compareBlock_nil] using firstEarlier
  | cons second rest ih =>
    rw [compareBlock_cons]
    exact ih (base+2) (base+1) (by omega)

theorem compareBlock_ready (largest : Bool) (base first : Nat) (rest : List Nat)
    (firstEarlier : first < base) (restEarlier : ∀ j ∈ rest, j < base) :
    CircuitReady base (compareBlock largest base first rest).gates := by
  induction rest generalizing base first with
  | nil => rw [compareBlock_nil]; trivial
  | cons second rest ih =>
    have secondEarlier := restEarlier second List.mem_cons_self
    rw [compareBlock_cons]
    apply CircuitReady.append
    · cases largest
      · change (second < base ∧ first < base ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat)) ∧
          (second < base+1 ∧ base < base+1 ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat)) ∧ True
        exact ⟨⟨secondEarlier,firstEarlier,by decide,by decide,by decide⟩,
          ⟨by omega,by omega,by decide,by decide,by decide⟩,trivial⟩
      · change (first < base ∧ second < base ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat)) ∧
          (second < base+1 ∧ base < base+1 ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat)) ∧ True
        exact ⟨⟨firstEarlier,secondEarlier,by decide,by decide,by decide⟩,
          ⟨by omega,by omega,by decide,by decide,by decide⟩,trivial⟩
    · rw [compareGates_length]
      exact ih (base+2) (base+1) (by omega) (fun j member =>
        (restEarlier j (List.mem_cons_of_mem _ member)).trans (by omega))

private def leftShift (largest : Bool) (offset : Nat → Rat) (base : Nat) : Rat :=
  (if largest then offset base else -offset base)+offset (base+1)

private theorem compareOp_add (largest : Bool) (a b c : Rat) :
    compareOp largest a b + c = compareOp largest (a+c) (b+c) := by
  cases largest
  · exact (min_add_add_right a b c).symm
  · exact (max_add_add_right a b c).symm

private theorem compareOp_in_range (largest : Bool) (a b lo hi : Rat)
    (aRange : lo ≤ a ∧ a ≤ hi) (bRange : lo ≤ b ∧ b ≤ hi) :
    lo ≤ compareOp largest a b ∧ compareOp largest a b ≤ hi := by
  cases largest
  · exact ⟨le_min aRange.1 bRange.1,(min_le_left ..).trans aRange.2⟩
  · exact ⟨aRange.1.trans (le_max_left ..),max_le aRange.2 bRange.2⟩

private theorem compareGates_evaluated (largest : Bool) (v offset : Nat → Rat) (a b base : Nat)
    (steps : GateEquations v offset base (compareGates largest a b base))
    (aRange : 1/8 ≤ v a ∧ v a ≤ 7/8) (bRange : 1/8 ≤ v b ∧ v b ≤ 7/8)
    (firstBound : |offset base| ≤ 1/32) (secondBound : |offset (base+1)| ≤ 1/32) :
    v (base+1) = compareOp largest (v a+leftShift largest offset base) (v b+offset (base+1)) := by
  cases largest
  · rw [minimumGates_evaluated v offset a b base steps aRange bRange firstBound secondBound]
    simp only [compareOp,leftShift,Bool.false_eq_true,↓reduceIte,sub_eq_add_neg,add_assoc]
  · rw [maximumGates_evaluated v offset a b base steps aRange bRange firstBound secondBound]
    simp only [compareOp,leftShift,↓reduceIte,add_assoc]

/-- The first leaf receives every left offset. Each later leaf
receives the right offset at its insertion and the left offsets
from later comparators. -/
noncomputable def comparisonOffsets (largest : Bool) (offset : Nat → Rat) : Nat → Nat → Rat × List Rat
  | _, 0 => (0,[])
  | base, n+1 =>
    let later := comparisonOffsets largest offset (base+2) n
    (leftShift largest offset base+later.1,(offset (base+1)+later.1)::later.2)

theorem comparisonOffsets_length (largest : Bool) (offset : Nat → Rat) (base n : Nat) :
    (comparisonOffsets largest offset base n).2.length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp only [comparisonOffsets,List.length_cons,ih]

private theorem leftShift_abs_le (largest : Bool) (offset : Nat → Rat) (base : Nat) (noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) : |leftShift largest offset base| ≤ 2*noise := by
  cases largest
  · dsimp only [leftShift]
    rw [ite_eq_right (by decide : false ≠ true)]
    have pair := abs_add_le (-offset base) (offset (base+1))
    rw [abs_neg] at pair
    linarith only [pair,bounded base,bounded (base+1)]
  · simp only [leftShift,↓reduceIte]
    have pair := abs_add_le (offset base) (offset (base+1))
    linarith only [pair,bounded base,bounded (base+1)]

theorem comparisonOffsets_bounded (largest : Bool) (offset : Nat → Rat) (base n : Nat) (noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) :
    let correction := comparisonOffsets largest offset base n
    |correction.1| ≤ 2*noise*n ∧ ∀ d ∈ correction.2, |d| ≤ 2*noise*n := by
  have nonneg := (abs_nonneg _).trans (bounded base)
  induction n generalizing base with
  | zero => simp [comparisonOffsets]
  | succ n ih =>
    obtain ⟨first,rest⟩ := ih (base+2)
    dsimp only [comparisonOffsets]
    have left := leftShift_abs_le largest offset base noise bounded
    have firstTriangle := abs_add_le (leftShift largest offset base) (comparisonOffsets largest offset (base+2) n).1
    have secondTriangle := abs_add_le (offset (base+1)) (comparisonOffsets largest offset (base+2) n).1
    push_cast
    refine ⟨by linarith only [firstTriangle,left,first],?_⟩
    intro d present
    rcases List.mem_cons.mp present with rfl | later
    · linarith only [secondTriangle,bounded (base+1),first,nonneg]
    · linarith only [rest d later,nonneg]

/-- The comparator folds exactly over its inputs with fixed additive
corrections. The input margin pays for every intermediate result. -/
theorem compareBlock_evaluated (largest : Bool) (v offset : Nat → Rat) (base first : Nat)
    (rest : List Nat) (lo hi noise : Rat)
    (firstRange : lo ≤ v first ∧ v first ≤ hi) (restRange : ∀ j ∈ rest, lo ≤ v j ∧ v j ≤ hi)
    (lower : 1/8+2*noise*rest.length ≤ lo) (upper : hi+2*noise*rest.length ≤ 7/8)
    (bounded : ∀ j, |offset j| ≤ noise) (noiseSmall : noise ≤ 1/32)
    (steps : GateEquations v offset base (compareBlock largest base first rest).gates) :
    let corrections := comparisonOffsets largest offset base rest.length
    v (compareBlock largest base first rest).output =
      (List.zipWith (fun j e => v j+e) rest corrections.2).foldl (compareOp largest) (v first+corrections.1) := by
  have nonneg := (abs_nonneg _).trans (bounded base)
  induction rest generalizing base first lo hi with
  | nil => simp only [compareBlock_nil,List.length_nil,comparisonOffsets,List.zipWith_nil_left,List.foldl_nil,add_zero]
  | cons second rest ih =>
    rw [compareBlock_cons] at steps ⊢
    obtain ⟨here,later⟩ := steps.split
    rw [compareGates_length] at later
    have secondRange := restRange second List.mem_cons_self
    have pay : 0 ≤ 2*noise*(second::rest).length := by positivity
    have inInterval (j : Nat) (range : lo ≤ v j ∧ v j ≤ hi) : 1/8 ≤ v j ∧ v j ≤ 7/8 :=
      ⟨by linarith only [range.1,lower,pay],by linarith only [range.2,upper,pay]⟩
    have compare := compareGates_evaluated largest v offset first second base here (inInterval first firstRange)
      (inInterval second secondRange) ((bounded base).trans noiseSmall) ((bounded (base+1)).trans noiseSmall)
    have left := abs_le.mp (leftShift_abs_le largest offset base noise bounded)
    have right := abs_le.mp (bounded (base+1))
    have joined : lo-2*noise ≤ v (base+1) ∧ v (base+1) ≤ hi+2*noise := by
      rw [compare]
      exact compareOp_in_range largest _ _ _ _
        ⟨by linarith only [firstRange.1,left.1],by linarith only [firstRange.2,left.2]⟩
        ⟨by linarith only [secondRange.1,right.1,nonneg],by linarith only [secondRange.2,right.2,nonneg]⟩
    have tailRange (j : Nat) (present : j ∈ rest) : lo-2*noise ≤ v j ∧ v j ≤ hi+2*noise := by
      have h := restRange j (List.mem_cons_of_mem _ present)
      exact ⟨by linarith only [h.1,nonneg],by linarith only [h.2,nonneg]⟩
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at lower upper
    have eq := ih (base+2) (base+1) (lo-2*noise) (hi+2*noise) joined tailRange
      (by nlinarith only [lower]) (by nlinarith only [upper]) later
    dsimp only at eq ⊢
    rw [eq,compare,compareOp_add]
    simp only [List.length_cons,comparisonOffsets,List.zipWith_cons_cons,List.foldl_cons,
      ← add_assoc]

end TFNP.QuadraticKKT.Backpropagation
