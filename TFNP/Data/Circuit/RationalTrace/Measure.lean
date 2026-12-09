import TFNP.Data.Circuit.RationalTrace.Precision
import TFNP.Data.Circuit.Boolean

/-!
# Arithmetic circuit size for witness bounds

Each gate contributes one unit to the measure. A literal gate also contributes
the encoded length of its rational constant. The measure is below the encoding
length and bounds both the number of gates and the size of every literal.
-/

namespace TFNP.RationalCircuit

open PTime.Encoding

ptime_encoding gateListEncoding : List Gate

def Gate.measure : Gate → Nat
  | .constant r => 1 + r.encodedLength
  | _ => 1

private theorem Gate.measure_le (g : Gate) : g.measure ≤ (Gate.binaryEncoding.encode g).length := by
  have built (tag : Nat) (fields : Bits) : 1 ≤ (constructor tag fields).length := by
    simp only [constructor, List.length_append, encodeNat_length]
    omega
  cases g with
  | input i => exact built _ _
  | constant r =>
    change 1 + r.encodedLength ≤ (constructor 1 (Rational.binaryEncoding.encode r ++ [])).length
    simp only [Rational.encodedLength_eq, constructor, encodeNat_one, List.length_append,
      List.length_cons, List.length_nil]
    omega
  | add a b => exact built _ _
  | sub a b => exact built _ _
  | mul a b => exact built _ _
  | min a b => exact built _ _
  | max a b => exact built _ _

def circuitMeasure (gates : List Gate) : Nat :=
  gates.foldl (fun n gate => n + gate.measure) 0

def Circuit.measure (c : Circuit) : Nat := circuitMeasure c.gates

private theorem circuitMeasure_fold (gates : List Gate) (start : Nat) :
    gates.foldl (fun n gate => n + gate.measure) start = start + circuitMeasure gates := by
  induction gates generalizing start with
  | nil => simp [circuitMeasure]
  | cons g gs ih =>
    simp only [circuitMeasure, List.foldl_cons, Nat.zero_add]
    rw [ih, ih, Nat.add_assoc]

private theorem circuitMeasure_cons (g : Gate) (gs : List Gate) :
    circuitMeasure (g :: gs) = g.measure + circuitMeasure gs := by
  change gs.foldl (fun n g => n + g.measure) (0 + g.measure) = _
  rw [Nat.zero_add]
  exact circuitMeasure_fold gs g.measure

theorem Circuit.measure_le_of_literal_bound (c : Circuit) (limit : Nat)
    (bounded : ∀ q, Gate.constant q ∈ c.gates → q.encodedLength ≤ limit) :
    c.measure ≤ c.gates.length * (1 + limit) := by
  unfold Circuit.measure
  generalize c.gates = gates at *
  induction gates with
  | nil => simp [circuitMeasure]
  | cons gate rest ih =>
    have head : gate.measure ≤ 1 + limit := by
      cases gate <;> simp only [Gate.measure]
      all_goals first | exact Nat.le_add_right .. | exact Nat.add_le_add_left (bounded _ (List.mem_cons_self ..)) _
    have tail := ih (fun q h => bounded q (List.mem_cons_of_mem _ h))
    rw [circuitMeasure_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem Circuit.gates_length_le (c : Circuit) : c.gates.length ≤ c.measure := by
  unfold Circuit.measure
  generalize c.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have one : 1 ≤ g.measure := by cases g <;> simp [Gate.measure]
    rw [circuitMeasure_cons]
    simp only [List.length_cons]
    omega

theorem Circuit.literal_length_le (c : Circuit) (q : Rational)
    (h : Gate.constant q ∈ c.gates) : q.encodedLength ≤ c.measure := by
  unfold Circuit.measure
  generalize c.gates = gs at *
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [circuitMeasure_cons]
    rcases List.mem_cons.mp h with same | later
    · rw [← same, Gate.measure]
      omega
    · exact (ih later).trans (Nat.le_add_left _ _)

private theorem circuitMeasure_le (gs : List Gate) :
    circuitMeasure gs ≤ (gateListEncoding.encode gs).length := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    rw [circuitMeasure_cons]
    have h := g.measure_le
    change g.measure + circuitMeasure gs ≤ (constructor 1
      (Gate.binaryEncoding.encode g ++ (gateListEncoding.encode gs ++ []))).length
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
    omega

theorem Circuit.measure_le_size (c : Circuit) : c.measure ≤ (Circuit.binaryEncoding.encode c).length := by
  rcases c with ⟨ports, gs, outputs⟩
  have h := circuitMeasure_le gs
  change circuitMeasure gs ≤ (constructor 0 (unitPortsEncoding.encode ports ++
    (gateListEncoding.encode gs ++ (outputPortsEncoding.encode outputs ++ [])))).length
  simp only [constructor, List.length_append]
  omega

end TFNP.RationalCircuit
