import TFNP.Data.Circuit.RationalTrace.Basic

/-! # Every exact trace entry is a normalized rational -/

namespace TFNP.RationalCircuit

theorem evaluateGates_valid (ports before : List Rational) (gates : List Gate) :
    ∀ z ∈ evaluateGates ports before gates, z.valid = true := by
  induction gates generalizing before with
  | nil => simp [evaluateGates]
  | cons g gs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with first | later
    · exact first.symm ▸ Rational.normalize_valid _
    · exact ih _ _ later

theorem Circuit.evaluated_read_valid (c : Circuit) (ports : List Rational) (i : Nat) :
    (read (c.evaluate ports) i).valid = true := by
  cases eq : (c.evaluate ports)[i]? with
  | none => simp [read, eq, Rational.valid_iff, Rational.zero]
  | some r =>
    have h := evaluateGates_valid ports [] c.gates r (List.mem_of_getElem? eq)
    simpa only [read, eq, Option.getD_some] using h

end TFNP.RationalCircuit
