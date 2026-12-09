import TFNP.Data.Circuit.BooleanEvaluation
import TFNP.Data.Circuit.Unsigned

/-!
# CircuitFlip

Interpret the output of a Boolean circuit as an unsigned cost. Find an
assignment whose cost cannot be lowered by flipping one input bit.

## References

Johnson, Papadimitriou and Yannakakis, §3 and Theorem 1 of
[How Easy Is Local Search?](https://doi.org/10.1016/0022-0000(88)90046-3).
-/

namespace TFNP.CircuitFlip

open PTime PTime.Encoding
open LocalOpt (unsigned)

abbrev Instance := BooleanCircuit

inductive Answer where
  | invalidInstance
  | assignment (bits : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

/-- Enumerate the neighbors in order of the flipped input position. -/
def neighbors : Bits → List Bits
  | [] => []
  | b :: rest => ((!b) :: rest) :: (neighbors rest).map (b :: ·)

theorem mem_neighbors_length {v w : Bits} (h : w ∈ neighbors v) : w.length = v.length := by
  induction v generalizing w with
  | nil => simp [neighbors] at h
  | cons b v ih =>
    simp only [neighbors, List.mem_cons, List.mem_map] at h
    obtain rfl | ⟨tail, hm, rfl⟩ := h
    · rfl
    · simp [ih hm]

def flipAt : Bits → Nat → Bits
  | [], _ => []
  | b :: rest, 0 => (!b) :: rest
  | b :: rest, i + 1 => b :: flipAt rest i

def indexedNeighbors (v : Bits) : List Bits := (List.range v.length).map (flipAt v)

theorem indexedNeighbors_eq (v : Bits) : indexedNeighbors v = neighbors v := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    rw [indexedNeighbors, List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, flipAt, List.map_map, Function.comp_def, neighbors]
    rw [← ih]
    simp only [indexedNeighbors, List.map_map, Function.comp_def]

def cost (c : Instance) (v : Bits) : Nat := unsigned (c.eval v)

def check : Instance × Answer → Bool
  | (c, .invalidInstance) => !c.valid
  | (c, .assignment v) =>
      let value := cost c v
      c.valid && v.length == c.inputWidth && (indexedNeighbors v).all (fun w => value ≤ cost c w)

def IsSolution (c : Instance) (a : Answer) : Prop := check (c, a) = true

theorem isSolution_assignment {c : Instance} {v : Bits} :
    IsSolution c (.assignment v) ↔ c.valid = true ∧ v.length = c.inputWidth ∧
      ∀ w ∈ neighbors v, cost c v ≤ cost c w := by
  simp [IsSolution, check, indexedNeighbors_eq, Bool.and_eq_true, and_assoc]

private theorem answer_length (c : Instance) (a : Answer) (h : IsSolution c a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 6 1).eval (BooleanCircuit.binaryEncoding.encode c).length := by
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.append_nil, List.length_cons, List.length_nil,
      TM.PolynomialBound.eval, pow_one]
    omega
  | assignment v =>
    have width := (isSolution_assignment.mp h).2.1
    have size := c.inputWidth_le_size
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, encodeNat_one, List.append_nil, List.length_cons, List.length_append,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := BooleanCircuit.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨6, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_encoding checkInputEncoding : Instance × Answer
ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro c a
    change constructor 0 (BooleanCircuit.binaryEncoding.encode c ++
      (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.CircuitFlip

namespace TFNP

def circuitFlip : FNPProblem := ⟨CircuitFlip.problem, ⟨CircuitFlip.verifier⟩⟩

end TFNP
