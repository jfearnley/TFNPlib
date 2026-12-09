import TFNP.Data.Circuit.BooleanEvaluation

/-! # Width contracts for certified Boolean circuit evaluation -/

namespace TFNP.BooleanCircuit

open PTime.Encoding

theorem eval_output_count (circuit : BooleanCircuit) (inputs : Bits) :
    (circuit.eval inputs).length = circuit.outputs.length := eval_length circuit inputs

theorem evaluate_output_count (input : BooleanCircuit × Bits) :
    (evaluate input).length = input.1.outputs.length := eval_length input.1 input.2

ptime_source_postcondition eval using eval_output_count
ptime_source_postcondition evaluate using evaluate_output_count

end TFNP.BooleanCircuit
