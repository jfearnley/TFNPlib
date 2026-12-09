import TFNP.Data.Circuit.Boolean

/-! # Certified evaluation of a Boolean circuit -/

namespace TFNP.BooleanCircuit

open PTime.Encoding

def evaluate (input : BooleanCircuit × Bits) : Bits := input.1.eval input.2

ptime_encoding evaluationInputEncoding : BooleanCircuit × Bits
ptime_compile evaluate

end TFNP.BooleanCircuit
