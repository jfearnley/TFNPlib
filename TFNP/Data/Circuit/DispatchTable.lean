import TFNP.Data.Circuit.ConstantMatch
import TFNP.Data.Circuit.Conditional

/-!
# Boolean transition table dispatch

Encode a table of input keys and output values as an acyclic circuit.
The first matching row determines the output. The default row is
used if there is no match.
-/

namespace TFNP.BooleanCircuit

def fitBits (ports : List Unit) (values : Bits) : Bits :=
  (List.range ports.length).map fun i => values[i]?.getD false

@[simp] theorem fitBits_length (ports : List Unit) (values : Bits) :
    (fitBits ports values).length = ports.length := by
  simp [fitBits]

def dispatchRows (inputs outputs : List Unit) : List (Bits × Bits) → BooleanCircuit
  | [] => constantFor inputs (fitBits outputs [])
  | (key,value) :: later =>
    choose (constantMatcher (inputs,key)) (constantFor inputs (fitBits outputs value)) (dispatchRows inputs outputs later)

def dispatchTable (input : List Unit × List Unit × List (Bits × Bits)) : BooleanCircuit :=
  dispatchRows input.1 input.2.1 input.2.2

def dispatchValue (outputs : List Unit) (rows : List (Bits × Bits)) (input : Bits) : Bits :=
  let value := (rows.find? (fun row => input == row.1)).map Prod.snd
  fitBits outputs (value.getD [])

theorem dispatchRows_correct (inputs outputs : List Unit) (rows : List (Bits × Bits))
    (input : Bits) (fitInput : input.length = inputs.length) :
    (dispatchRows inputs outputs rows).valid = true ∧
      (dispatchRows inputs outputs rows).inputWidth = inputs.length ∧
      (dispatchRows inputs outputs rows).outputWidth = outputs.length ∧
      (dispatchRows inputs outputs rows).eval input = dispatchValue outputs rows input := by
  induction rows with
  | nil =>
    exact ⟨constantFor_valid .., rfl, by simp [dispatchRows, constantFor, outputWidth],
      constantFor_eval _ _ _⟩
  | cons row later ih =>
    rcases row with ⟨key,value⟩
    let test := constantMatcher (inputs,key)
    let yes := constantFor inputs (fitBits outputs value)
    let no := dispatchRows inputs outputs later
    have testWidth : test.inputWidth = inputs.length := rfl
    have yesInput : yes.inputWidth = inputs.length := rfl
    have yesWidth : yes.outputWidth = outputs.length := by simp [yes, constantFor, outputWidth]
    have caseCorrect := choose_correct test yes no input (input == key) (constantMatcher_valid _ _)
      (constantFor_valid _ _) ih.1 (testWidth.trans yesInput.symm) (testWidth.trans ih.2.1.symm)
      (fitInput.trans testWidth.symm) (yesWidth.trans ih.2.2.1.symm) (constantMatcher_eval _ _ _ fitInput)
    refine ⟨caseCorrect.1, caseCorrect.2.1.trans testWidth, caseCorrect.2.2.1.trans yesWidth, ?_⟩
    change (choose test yes no).eval input = _
    rw [caseCorrect.2.2.2]
    simp only [yes, constantFor_eval, no, ih.2.2.2]
    cases tested : input == key <;> simp [tested, dispatchValue]

end TFNP.BooleanCircuit
