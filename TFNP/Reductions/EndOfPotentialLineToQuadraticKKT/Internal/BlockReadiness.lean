import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CoefficientEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ComparisonEvaluation

/-! # Index and denominator invariants for clipped circuit blocks -/

namespace TFNP.QuadraticKKT.Backpropagation

structure BlockReady (base : Nat) (block : ClippedBlock) : Prop where
  gates : CircuitReady base block.gates
  next : block.next = base+block.gates.length
  output : block.output < block.next

theorem BlockReady.start_le {base : Nat} {block : ClippedBlock} (h : BlockReady base block) : base ≤ block.next := by
  rw [h.next]
  omega

theorem constantGate_validAt (q : Rational) (base : Nat) (basePos : 0 < base) (den : 0 < q.denominator) :
    (constantGate q).ValidAt base := ⟨basePos,basePos,Nat.zero_lt_one,Nat.zero_lt_one,den⟩

theorem scaleGate_validAt (j base : Nat) (a b : Rational) (earlier : j < base)
    (aPos : 0 < a.denominator) (bPos : 0 < b.denominator) : (scaleGate j a b).ValidAt base :=
  ⟨earlier,Nat.zero_lt_of_lt earlier,aPos,Nat.zero_lt_one,bPos⟩

theorem compareBlock_valid (largest : Bool) (base first : Nat) (rest : List Nat)
    (firstEarlier : first < base) (restEarlier : ∀ j ∈ rest, j < base) :
    BlockReady base (compareBlock largest base first rest) :=
  ⟨compareBlock_ready largest base first rest firstEarlier restEarlier,
    by rw [compareBlock_length,compareBlock_next],
    compareBlock_output_lt largest base first rest firstEarlier⟩

private theorem dyadicGates_ready (operand : Nat) (wires : List Nat) (accumulator base : Nat)
    (operandEarlier : operand < base) (wireEarlier : ∀ w ∈ wires, w < base) (accEarlier : accumulator < base) :
    CircuitReady base (dyadicGates operand wires accumulator base) := by
  induction wires generalizing accumulator base with
  | nil => trivial
  | cons wire rest ih =>
    have bitEarlier := wireEarlier wire List.mem_cons_self
    have unit : 0 < (1 : Nat) := Nat.zero_lt_one
    have half : 0 < (2 : Nat) := by decide
    have quarter : 0 < (4 : Nat) := by decide
    change (operand < base ∧ wire < base ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat) ∧ 0 < (1 : Nat)) ∧
      (base < base+1 ∧ wire < base+1 ∧ 0 < (1 : Nat) ∧ 0 < (4 : Nat) ∧ 0 < (4 : Nat)) ∧
      (accumulator < (base+1)+1 ∧ base+1 < (base+1)+1 ∧ 0 < (2 : Nat) ∧ 0 < (2 : Nat) ∧ 0 < (1 : Nat)) ∧
      CircuitReady ((base+1)+1+1) (dyadicGates operand rest (base+2) (base+3))
    refine ⟨⟨operandEarlier,bitEarlier,unit,unit,unit⟩,⟨by omega,by omega,unit,quarter,quarter⟩,
      ⟨by omega,by omega,half,half,unit⟩,?_⟩
    exact ih (base+2) (base+3) (by omega) (fun w h => (wireEarlier w (List.mem_cons_of_mem _ h)).trans (by omega))
      (by omega)

theorem coefficientBlock_ready (operand : Nat) (coordinate : Option Nat) (wires : List Nat) (base : Nat)
    (operandEarlier : operand < base) (coordinateEarlier : ∀ j, coordinate = some j → j < base)
    (wireEarlier : ∀ w ∈ wires, w < base) :
    BlockReady base (coefficientBlock operand coordinate wires base) := by
  let d := dyadicGates operand wires base (base+1)
  let last := base+1+d.length
  have digitsReady : CircuitReady (base+1) d := dyadicGates_ready operand wires base (base+1)
    (by omega) (fun w mem => (wireEarlier w mem).trans (by omega)) (by omega)
  have lastPos : 0 < last := by unfold last; omega
  have lastEarlier : last-1 < last := by omega
  refine ⟨?_,coefficientBlock_next operand coordinate wires base,?_⟩
  · change (constantGate ⟨1,4⟩).ValidAt base ∧ CircuitReady (base+1) (d++[_])
    refine ⟨constantGate_validAt _ _ (by omega) (by decide),CircuitReady.append digitsReady ?_⟩
    cases coordinate with
    | none =>
      exact ⟨scaleGate_validAt (last-1) last Rational.one ⟨1,8⟩ lastEarlier (by decide) (by decide),trivial⟩
    | some j =>
      change (last-1 < last ∧ j < last ∧ 0 < (1 : Nat) ∧ 0 < (8 : Nat) ∧ 0 < (4 : Nat)) ∧ True
      exact ⟨⟨lastEarlier,(coordinateEarlier j rfl).trans (by dsimp only [last]; omega),by decide,by decide,by decide⟩,trivial⟩
  · change last < last+1
    omega

theorem planeBlock_ready (base : Nat) (operand : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (operandEarlier : operand.1 < base ∧ operand.2.1 < base ∧ operand.2.2 < base)
    (axisEarlier : 1 < base) (wiresEarlier : ∀ w ∈ wires, w < base) :
    BlockReady base (planeBlock base operand width wires) := by
  let fixed := coefficientBlock operand.1 none (wires.take width).reverse base
  let alongX := coefficientBlock operand.2.1 (some 0) ((wires.drop width).take width).reverse fixed.next
  let alongY := coefficientBlock operand.2.2 (some 1) ((wires.drop (2*width)).take width).reverse alongX.next
  have fixedReady : BlockReady base fixed := coefficientBlock_ready _ _ _ _ operandEarlier.1
    (fun _ eq => by contradiction)
    (fun w mem => wiresEarlier w (List.mem_of_mem_take (List.mem_reverse.mp mem)))
  have xReady : BlockReady fixed.next alongX := coefficientBlock_ready _ _ _ _
    (operandEarlier.2.1.trans_le fixedReady.start_le)
    (fun j eq => (Option.some.inj eq).symm ▸ (by omega : 0 < base).trans_le fixedReady.start_le)
    (fun w mem => (wiresEarlier w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp mem)))).trans_le
      fixedReady.start_le)
  have composed : base ≤ alongX.next := fixedReady.start_le.trans xReady.start_le
  have yReady : BlockReady alongX.next alongY := coefficientBlock_ready _ _ _ _
    (operandEarlier.2.2.trans_le composed)
    (fun j eq => (Option.some.inj eq).symm ▸ axisEarlier.trans_le composed)
    (fun w mem => (wiresEarlier w (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp mem)))).trans_le
      composed)
  let add := fun a b => AffineGate.mk a b Rational.one Rational.one ⟨-1,2⟩
  have sumReady : CircuitReady alongY.next [add fixed.output alongX.output,add alongY.next alongY.output] := by
    have firstEarlier := fixedReady.output.trans_le (xReady.start_le.trans yReady.start_le)
    have secondEarlier := xReady.output.trans_le yReady.start_le
    have lastEarlier := yReady.output
    have one : 0 < (1 : Nat) := by decide
    have two : 0 < (2 : Nat) := by decide
    exact ⟨⟨firstEarlier,secondEarlier,one,one,two⟩,
      ⟨Nat.lt_succ_self _,lastEarlier.trans (Nat.lt_succ_self _),one,one,two⟩,trivial⟩
  have sub : CircuitReady alongX.next (alongY.gates++[add fixed.output alongX.output,add alongY.next alongY.output]) :=
    yReady.gates.append (yReady.next ▸ sumReady)
  have suffix : CircuitReady fixed.next
      (alongX.gates++(alongY.gates++[add fixed.output alongX.output,add alongY.next alongY.output])) := by
    exact xReady.gates.append (xReady.next ▸ sub)
  refine ⟨?_,?_,?_⟩
  · change CircuitReady base (fixed.gates++alongX.gates++alongY.gates++[_ ,_])
    rw [List.append_assoc,List.append_assoc]
    exact fixedReady.gates.append (fixedReady.next ▸ suffix)
  · change alongY.next+2 = base+(fixed.gates++alongX.gates++alongY.gates++[_,_]).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    have a := fixedReady.next
    have b := xReady.next
    have c := yReady.next
    omega
  · change alongY.next+1 < alongY.next+2
    omega

/-- A fold that appends ready blocks preserves both the layout and
the availability of all returned wires. -/
theorem foldBlocks_ready {α : Type} (build : α → Nat → ClippedBlock) (items : List α)
    (origin : Nat) (initial : List AffineGate × Nat × List Nat)
    (gatesReady : CircuitReady origin initial.1) (nextEq : initial.2.1 = origin+initial.1.length)
    (outsEarlier : ∀ j ∈ initial.2.2, j < initial.2.1)
    (stepReady : ∀ a ∈ items, ∀ base, initial.2.1 ≤ base → BlockReady base (build a base)) :
    let out := items.foldl (fun state item =>
      let b := build item state.2.1
      (state.1++b.gates,b.next,state.2.2++[b.output])) initial
    CircuitReady origin out.1 ∧ out.2.1 = origin+out.1.length ∧ ∀ j ∈ out.2.2, j < out.2.1 := by
  induction items generalizing initial with
  | nil => exact ⟨gatesReady,nextEq,outsEarlier⟩
  | cons a rest ih =>
    let b := build a initial.2.1
    have bReady : BlockReady initial.2.1 b := stepReady a List.mem_cons_self initial.2.1 le_rfl
    have shifted : CircuitReady (origin+initial.1.length) b.gates := by rw [← nextEq]; exact bReady.gates
    have bGatesReady := gatesReady.append shifted
    have bNext : b.next = origin+(initial.1++b.gates).length := by
      rw [bReady.next,nextEq,List.length_append,Nat.add_assoc]
    have bOuts (j : Nat) (mem : j ∈ initial.2.2++[b.output]) : j < b.next := by
      rcases List.mem_append.mp mem with previous | current
      · exact (outsEarlier j previous).trans_le bReady.start_le
      · rw [List.mem_singleton.mp current]
        exact bReady.output
    exact ih _ bGatesReady bNext bOuts (fun a member base le =>
      stepReady a (List.mem_cons_of_mem _ member) base (bReady.start_le.trans le))

end TFNP.QuadraticKKT.Backpropagation
