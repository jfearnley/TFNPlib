import TFNP.Data.Circuit.BooleanToArithmeticComparison

/-! # Each arithmetic gate block agrees with its Boolean gate -/

namespace TFNP.BooleanArithmetic

open RationalCircuit

private theorem bitLiteral_correct (value : Bool) : (bitLiteral value).toRat = bit value := by
  cases value <;> rfl

theorem block_correct {ports values : Nat → Rat} (slots : List Unit) (i : Nat) (g : BooleanGate)
    (inputs prior : Bits) (portsCount : Nat) (ready : g.ready portsCount i = true)
    (compareFits : ∀ left right, g = .equal left right → left.length ≤ slots.length)
    (one : values 0 = 1) (portValues : ∀ j, ports j = bit (inputs[j]?.getD false))
    (wireValues : ∀ j < i, values (originalWire slots j) = bit (prior[j]?.getD false))
    (evaluated : Evaluated ports values (1+blockWidth slots*i) (block slots i g)) :
    values (originalWire slots i) = bit (g.eval inputs prior) := by
  let base := 1+blockWidth slots*i
  let blank := Gate.constant Rational.zero
  let padding := List.replicate (5*slots.length+3) blank
  let wire := originalWire slots
  have last (before : List Gate) (gate : Gate) (shape : block slots i g = before ++ [gate]) :
      values (wire i) = gate.eval ports values := by
    have all : Evaluated ports values base (before ++ [gate]) := shape ▸ evaluated
    have atEnd := all.append.2 0 (by change 0 < 1; decide)
    have room := block_length slots i g
    rw [shape,List.length_append] at room
    have index : base+before.length+0 = wire i := by
      dsimp only [base,wire,originalWire]
      rw [Nat.mul_succ]
      change before.length+1 = blockWidth slots at room
      omega
    simpa only [List.getElem_cons_zero,index] using atEnd
  cases g with
  | input j =>
    exact (last padding (.input j) rfl).trans (portValues j)
  | const b =>
    exact (last padding (.constant (bitLiteral b)) rfl).trans (bitLiteral_correct b)
  | not j =>
    have priorWire := wireValues j (of_decide_eq_true ready)
    change values (wire i) = bit (!(prior[j]?.getD false))
    rw [last padding (.sub 0 (wire j)) rfl]
    change values 0-values (wire j) = _
    rw [one,priorWire]
    exact complement_bit _
  | and j k =>
    simp only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    change values (wire i) = bit (prior[j]?.getD false && prior[k]?.getD false)
    rw [last padding (.min (wire j) (wire k)) rfl]
    change min (values (wire j)) (values (wire k)) = _
    rw [wireValues j ready.1,wireValues k ready.2,min_bit]
  | or j k =>
    simp only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    change values (wire i) = bit (prior[j]?.getD false || prior[k]?.getD false)
    rw [last padding (.max (wire j) (wire k)) rfl]
    change max (values (wire j)) (values (wire k)) = _
    rw [wireValues j ready.1,wireValues k ready.2,max_bit]
  | select c y n =>
    simp only [BooleanGate.ready,Bool.and_eq_true,decide_eq_true_eq] at ready
    let atSelect := base+5*slots.length
    let before := List.replicate (5*slots.length) blank
    let gates := [Gate.sub 0 (wire c),.min (wire c) (wire y),.min atSelect (wire n),
      .max (atSelect+1) (atSelect+2)]
    have all : Evaluated ports values base (before ++ gates) := evaluated
    have ops : Evaluated ports values atSelect gates := by
      simpa only [atSelect,before,List.length_replicate] using all.append.2
    have complement : values atSelect = values 0-values (wire c) := by
      exact ops 0 (by change 0 < 4; decide)
    have yes : values (atSelect+1) = min (values (wire c)) (values (wire y)) := ops 1 (by change 1 < 4; decide)
    have no : values (atSelect+2) = min (values atSelect) (values (wire n)) := ops 2 (by change 2 < 4; decide)
    have result : values (atSelect+3) = max (values (atSelect+1)) (values (atSelect+2)) := ops 3 (by change 3 < 4; decide)
    have address : wire i = atSelect+3 := by
      dsimp only [wire,atSelect,base,originalWire,blockWidth]
      rw [Nat.mul_succ]
      omega
    change values (wire i) = bit (if prior[c]?.getD false then prior[y]?.getD false else prior[n]?.getD false)
    rw [address,result,yes,no,complement,one,wireValues c ready.1.1,wireValues y ready.1.2,wireValues n ready.2]
    exact select_bit _ _ _
  | equal left right =>
    let body := comparisonBody slots base left right
    let acc := comparisonOutput base slots.length
    let flag := (left.map (fun j => prior[j]?.getD false)) == (right.map (fun j => prior[j]?.getD false))
    change values (wire i) = bit flag
    by_cases same : left.length = right.length
    · have test : (left.length == right.length) = true := beq_iff_eq.mpr same
      have sh : block slots i (.equal left right) = body ++ [blank,blank,blank,.min acc acc] := by
        simp only [block,test,↓reduceIte,acc,comparisonOutput_isEmpty,base,body,blank]
      have bodySteps : Evaluated ports values base body := (sh ▸ evaluated).append.1
      have l : ∀ j ∈ left, values (wire j) = bit (prior[j]?.getD false) := by
        intro j present
        exact wireValues j (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).1 j present))
      have r : ∀ j ∈ right, values (wire j) = bit (prior[j]?.getD false) := by
        intro j present
        exact wireValues j (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ready).2 j present))
      have value : values acc = bit flag :=
        comparisonBody_result slots base left right (fun j => prior[j]?.getD false) one l r bodySteps same
          (compareFits left right rfl)
      rw [last (body ++ [blank,blank,blank]) (.min acc acc) (by rw [List.append_assoc]; exact sh)]
      change min (values acc) (values acc) = _
      rw [min_self,value]
    · have test : ¬(left.length == right.length) = true := fun h => same (beq_iff_eq.mp h)
      have absent : flag = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have lengths := congrArg List.length (beq_iff_eq.mp h)
        exact same (by simpa only [List.length_map] using lengths)
      rw [last (body ++ [blank,blank,blank]) blank (by simp only [block,ite_eq_right test,List.append_assoc]; rfl),
        absent]
      rfl

end TFNP.BooleanArithmetic
