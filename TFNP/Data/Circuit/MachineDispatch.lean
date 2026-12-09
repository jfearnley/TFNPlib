import TFNP.Data.Circuit.DispatchTable
import TFNP.Data.Circuit.MachineWindow
import TFNP.Data.Circuit.OneHot

/-!
# Boolean transition tables for fixed multitape machines

The table observes one state, the input symbol, and one symbol per
work tape. Its output gives the next state, each movement and write,
and the optional output bit.
-/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

abbrev Observation (tapes states : Nat) :=
  Option (Fin states) × Option Bool × (Fin tapes → Option Bool)

def symbolBits : Option Bool → Bits
  | none => [false,false]
  | some b => [true,b]

private theorem symbolBits_injective : Function.Injective symbolBits := by
  intro a b same
  cases a <;> cases b <;> simp_all [symbolBits]

def stateBits {states : Nat} (q : Option (Fin states)) : Bits :=
  oneHot (states+1) (q.elim 0 (fun i => i.val+1))

private theorem stateBits_injective {states : Nat} : Function.Injective (@stateBits states) := by
  intro a b same
  let index := fun q : Option (Fin states) => q.elim 0 (fun i => i.val+1)
  have inside (q : Option (Fin states)) : index q < states+1 := by
    cases q with
    | none => exact Nat.zero_lt_succ _
    | some t => exact Nat.succ_lt_succ t.isLt
  have left := readWire_oneHot (position := index a) (inside a)
  have right := readWire_oneHot (position := index b) (inside a)
  have sameBit := congrArg (fun bits => readWire bits (index a)) same
  change readWire (oneHot (states+1) (index a)) (index a) =
    readWire (oneHot (states+1) (index b)) (index a) at sameBit
  rw [left,right,beq_self_eq_true,eq_comm,beq_iff_eq] at sameBit
  cases a <;> cases b <;> simp_all [index, Fin.ext_iff]

private def symbols : List (Option Bool) := [none,some false,some true]

private theorem mem_symbols (value : Option Bool) : value ∈ symbols := by
  rcases value with _ | (value | value) <;> decide

private def workReads : (tapes : Nat) → List (Fin tapes → Option Bool)
  | 0 => [Fin.elim0]
  | n+1 => symbols.flatMap fun front => (workReads n).map fun tail => Fin.cases front tail

private theorem mem_workReads (tapes : Nat) (f : Fin tapes → Option Bool) : f ∈ workReads tapes := by
  induction tapes with
  | zero =>
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ tapes ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f 0,mem_symbols _, List.mem_map.mpr ⟨f ∘ Fin.succ, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def observations {tapes states : Nat} : List (Observation tapes states) :=
  (none :: (List.finRange states).map some).flatMap fun q =>
    symbols.flatMap fun input => (workReads tapes).map fun work => (q,input,work)

theorem mem_observations {tapes states : Nat} (view : Observation tapes states) : view ∈ observations := by
  rcases view with ⟨q,input,work⟩
  apply List.mem_flatMap.mpr
  refine ⟨q, ?_,List.mem_flatMap.mpr ⟨input,mem_symbols _,List.mem_map.mpr ⟨work,mem_workReads _ _,rfl⟩⟩⟩
  cases q <;> simp

def observationBits {tapes states : Nat} (view : Observation tapes states) : Bits :=
  stateBits view.1 ++ symbolBits view.2.1 ++ ((List.ofFn view.2.2).flatMap symbolBits)

theorem observationBits_length {tapes states : Nat} (view : Observation tapes states) :
    (observationBits view).length = states+1 + 2 + 2*tapes := by
  have symbolLength (symbol : Option Bool) : (symbolBits symbol).length = 2 := by cases symbol <;> rfl
  have blocks (xs : List (Option Bool)) : (xs.flatMap symbolBits).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, symbolLength, List.length_cons, ih]
      omega
  simp only [observationBits, stateBits, List.length_append, oneHot_length, symbolLength, blocks, List.length_ofFn]

private theorem symbolList_injective : Function.Injective (List.flatMap symbolBits) := by
  intro left
  induction left with
  | nil => intro right same; cases right with
    | nil => rfl
    | cons hd tl => cases hd <;> cases same
  | cons x xs ih =>
    intro right same
    cases right with
    | nil => cases x <;> cases same
    | cons y ys =>
      simp only [List.flatMap_cons] at same
      have sameHead : symbolBits x = symbolBits y := by
        have take := congrArg (List.take 2) same
        cases x <;> cases y <;> simp only [symbolBits, List.cons_append, List.nil_append,
          List.take_succ_cons, List.take_zero] at take ⊢ <;> exact take
      have sameTail : xs.flatMap symbolBits = ys.flatMap symbolBits := by
        rw [sameHead, List.append_cancel_left_eq] at same
        exact same
      rw [symbolBits_injective sameHead, ih sameTail]

theorem observationBits_injective {tapes states : Nat} :
    Function.Injective (@observationBits tapes states) := by
  rintro ⟨q,a,work⟩ ⟨r,b,other⟩ same
  simp only [observationBits, List.append_assoc] at same
  have state (u : Option (Fin states)) : (stateBits u).length = states+1 := oneHot_length ..
  have ss := congrArg (List.take (states+1)) same
  rw [← state q, List.take_left, state q, ← state r, List.take_left] at ss
  have qr := stateBits_injective ss
  subst r
  have tail := List.append_cancel_left same
  have symbolLength (u : Option Bool) : (symbolBits u).length = 2 := by cases u <;> rfl
  have sy := congrArg (List.take 2) tail
  rw [← symbolLength a, List.take_left, symbolLength a, ← symbolLength b, List.take_left] at sy
  have ab := symbolBits_injective sy
  subst b
  have rest := symbolList_injective (List.append_cancel_left tail)
  have eq : work = other := List.ofFn_injective rest
  subst other
  rfl

def directionBits (move : SignType) : Bits :=
  [decide ((move.cast : Int) < 0), decide (0 < (move.cast : Int))]

def writeBits : Option (Option Bool) → Bits
  | none => [false,false,false]
  | some symbol => true :: symbolBits symbol

def actionBits {tapes states : Nat} (action : Action tapes Bool (Fin states)) : Bits :=
  stateBits action.state ++ directionBits action.inputTape ++
    ((List.finRange tapes).flatMap fun i =>
      writeBits (action.workTapes i).1 ++ directionBits (action.workTapes i).2) ++
    symbolBits action.output

def idleAction {tapes states : Nat} : Action tapes Bool (Fin states) where
  state := none
  inputTape := 0
  workTapes := fun _ => (none,0)
  output := none

def observedAction {tapes states : Nat} (code : Code tapes (Fin states))
    (view : Observation tapes states) : Action tapes Bool (Fin states) :=
  match view.1 with
  | none => idleAction
  | some q => code.transition q view.2.1 view.2.2

theorem actionBits_length {tapes states : Nat} (action : Action tapes Bool (Fin states)) :
    (actionBits action).length = states+1+2+5*tapes+2 := by
  have writeLength (write : Option (Option Bool)) : (writeBits write).length = 3 := by
    rcases write with _ | (a | a) <;> rfl
  have symbolLength (symbol : Option Bool) : (symbolBits symbol).length = 2 := by cases symbol <;> rfl
  simp [actionBits, stateBits, directionBits, writeLength, symbolLength,
    List.length_flatMap, Nat.mul_comm]
  omega

def machineRows {tapes states : Nat} (code : Code tapes (Fin states)) : List (Bits × Bits) :=
  observations.map fun view => (observationBits view,actionBits (observedAction code view))

theorem machineRows_find {tapes states : Nat} (code : Code tapes (Fin states))
    (view : Observation tapes states) :
    ((machineRows code).find? fun row => row.1 == observationBits view) =
      some (observationBits view,actionBits (observedAction code view)) := by
  let row := fun view => (observationBits view,actionBits (observedAction code view))
  let test := fun w : Observation tapes states => (row w).1 == observationBits view
  change (observations.map row).find? _ = _
  rw [List.find?_map]
  have found : observations.find? test = some view := by
    cases result : observations.find? test with
    | none =>
      have absent := List.find?_eq_none.mp result view (mem_observations view)
      simp [test,row] at absent
    | some z =>
      have selected := (List.find?_eq_some_iff_append.mp result).1
      change (observationBits z == observationBits view) = true at selected
      exact congrArg some (observationBits_injective (beq_iff_eq.mp selected))
  change Option.map row (observations.find? test) = _
  rw [found]
  rfl

def machineDispatch {tapes states : Nat} (code : Code tapes (Fin states)) : BooleanCircuit :=
  dispatchTable (List.replicate (states+1+2+2*tapes) (),
    List.replicate (states+1+2+5*tapes+2) (),machineRows code)

private theorem fitBits_exact (ports : List Unit) (values : Bits) (width : values.length = ports.length) :
    fitBits ports values = values := by
  rw [fitBits, ← width]
  exact readRange values

theorem machineDispatch_correct {tapes states : Nat} (code : Code tapes (Fin states))
    (view : Observation tapes states) :
    (machineDispatch code).valid = true ∧
      (machineDispatch code).inputWidth = states+1+2+2*tapes ∧
      (machineDispatch code).outputWidth = states+1+2+5*tapes+2 ∧
      (machineDispatch code).eval (observationBits view) = actionBits (observedAction code view) := by
  let inputs := List.replicate (states+1+2+2*tapes) ()
  let outputs := List.replicate (states+1+2+5*tapes+2) ()
  have width : (observationBits view).length = inputs.length := by
    rw [observationBits_length, List.length_replicate]
  obtain ⟨valid,vin,vout,run⟩ := dispatchRows_correct inputs outputs (machineRows code) (observationBits view) width
  have pick : ((machineRows code).find? fun row => observationBits view == row.1) =
      some (observationBits view,actionBits (observedAction code view)) := by
    have tests : (fun row : Bits × Bits => observationBits view == row.1) =
        fun row => row.1 == observationBits view := by
      funext row
      simp [BEq.comm]
    rw [tests, machineRows_find]
  refine ⟨valid, ?_, ?_, ?_⟩
  · exact vin.trans (List.length_replicate ..)
  · exact vout.trans (List.length_replicate ..)
  · change (dispatchRows inputs outputs (machineRows code)).eval _ = _
    rw [run, dispatchValue, pick, Option.map_some, Option.getD_some]
    exact fitBits_exact outputs _ ((actionBits_length _).trans (List.length_replicate ..).symm)

end TFNP.MachineWindow
