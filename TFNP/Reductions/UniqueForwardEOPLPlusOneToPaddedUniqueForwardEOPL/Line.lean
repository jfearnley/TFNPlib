import TFNP.Problems.PaddedUniqueForwardEOPL

/-!
# Extending unit-increment forward lines to a common last potential

An original endpoint or a bad unit step starts a tail at the next potential.
The owner of every tail vertex is already a solution of the source problem.
An equal-potential collision between two original vertices is also a source
solution. This is the forward-only padding used before the OPDC construction.
-/

namespace TFNP.ForwardLinePadding

open PTime.Encoding
open LocalOpt (unsigned)
open UniqueForwardEOPL (Instance)

inductive Vertex where
  | original (owner : Bits)
  | tail (owner : Bits) (value : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

def Vertex.owner : Vertex → Bits
  | .original v | .tail v _ => v

def Vertex.value (x : Instance) : Vertex → Nat
  | .original v => x.value v
  | .tail _ p => p

def lastValue (x : Instance) : Nat := unsigned (true :: x.potential.outputs.map fun _ => true)

def active (x : Instance) : Vertex → Bool
  | .original v => x.valid && v.length == x.successor.inputWidth && v != x.successor.eval v
  | .tail v p => UniqueForwardEOPL.checkUnit (x, .endOrBadStep v) && x.value v < p && p ≤ lastValue x

def successor (x : Instance) (v : Vertex) : Vertex :=
  if active x v && v.value x < lastValue x then
    match v with
    | .original u =>
      if UniqueForwardEOPL.checkUnit (x, .endOrBadStep u) then .tail u (x.value u + 1)
      else .original (x.successor.eval u)
    | .tail u p => .tail u (p + 1)
  else v

theorem originalValue_lt_last (x : Instance) (v : Bits) : x.value v < lastValue x := by
  have fits := LocalOpt.unsigned_lt_pow (x.potential.eval v)
  rw [BooleanCircuit.eval_length] at fits
  change x.value v < _ at fits
  rw [lastValue, LocalOpt.unsigned_cons_true, List.length_map]
  exact fits.trans_le (Nat.le_add_right ..)

theorem lastValue_eq (x : Instance) : lastValue x = 2 ^ (x.potential.outputWidth + 1) - 1 := by
  let wires := true :: x.potential.outputs.map fun _ => true
  have zeros : unsigned (wires.map Bool.not) = 0 := by
    simp only [wires, List.map_cons, Bool.not_true, LocalOpt.unsigned_cons_false, List.map_map]
    induction x.potential.outputs with
    | nil => rfl
    | cons _ rest ih => exact ih
  have law := LocalOpt.unsigned_complement wires
  rw [zeros] at law
  simp only [wires, List.length_cons, List.length_map] at law
  have final : unsigned wires + 1 = 2 ^ (x.potential.outputs.length + 1) := by simpa only [Nat.zero_add] using law
  change unsigned wires = 2 ^ (x.potential.outputs.length + 1) - 1
  rw [← final, Nat.add_sub_cancel]

theorem active_original_iff (x : Instance) (v : Bits) : active x (.original v) = true ↔
    (x.valid = true ∧ v.length = x.successor.inputWidth) ∧ v ≠ x.successor.eval v := by
  simp [active]

theorem active_tail_iff (x : Instance) (v : Bits) (p : Nat) : active x (.tail v p) = true ↔
    (UniqueForwardEOPL.IsSolution true x (.endOrBadStep v) ∧ x.value v < p) ∧ p ≤ lastValue x := by
  simp [active, UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkUnit]

theorem active_value_le_last {x : Instance} {v : Vertex} (live : active x v = true) : v.value x ≤ lastValue x := by
  cases v with
  | original v => exact (originalValue_lt_last x v).le
  | tail v p => exact ((active_tail_iff x v p).mp live).2

theorem active_start {x : Instance} (valid : x.valid = true) : active x (.original x.successor.zero) = true := by
  have shape := valid
  simp only [Instance.valid, Bool.and_eq_true, bne_iff_ne] at shape
  exact (active_original_iff x _).mpr ⟨⟨valid, by simp [BooleanCircuit.zero, BooleanCircuit.inputWidth]⟩, shape.1.2.symm⟩

theorem follows {x : Instance} {v : Vertex} (live : active x v = true) (below : v.value x < lastValue x) :
    active x (successor x v) = true ∧ (successor x v).value x = v.value x + 1 := by
  cases v with
  | original v =>
    obtain ⟨⟨valid, width⟩, activeV⟩ := (active_original_iff x v).mp live
    by_cases ends : UniqueForwardEOPL.checkUnit (x, .endOrBadStep v) = true
    · have isBelow : x.value v < lastValue x := below
      have tail := (active_tail_iff x v (x.value v + 1)).mpr ⟨⟨ends, Nat.lt_succ_self _⟩, isBelow⟩
      simp only [successor, live, Bool.true_and, Vertex.value, isBelow, decide_true, ↓reduceIte, ends]
      exact ⟨tail, trivial⟩
    · have good : x.successor.eval (x.successor.eval v) ≠ x.successor.eval v ∧
          x.value (x.successor.eval v) = x.value v + 1 := by
        simpa [UniqueForwardEOPL.checkUnit, UniqueForwardEOPL.checkWith, valid, width, activeV] using ends
      have selfMap := valid
      simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at selfMap
      have nextWidth := (BooleanCircuit.eval_length x.successor v).trans selfMap.1.1.1.1.2.symm
      have nextLive := (active_original_iff x _).mpr ⟨⟨valid, nextWidth⟩, good.1.symm⟩
      have isBelow : x.value v < lastValue x := below
      simp only [successor, live, Bool.true_and, Vertex.value, isBelow, decide_true, ↓reduceIte, ends]
      exact ⟨nextLive, good.2⟩
  | tail v p =>
    obtain ⟨⟨source, ownerBelow⟩, _⟩ := (active_tail_iff x v p).mp live
    have newLive := (active_tail_iff x v (p + 1)).mpr ⟨⟨source, by omega⟩, below⟩
    have isBelow : p < lastValue x := below
    simp only [successor, live, Bool.true_and, Vertex.value, isBelow, decide_true, ↓reduceIte]
    exact ⟨newLive, trivial⟩

theorem last_recovers {x : Instance} {v : Vertex} (live : active x v = true) (top : v.value x = lastValue x) :
    UniqueForwardEOPL.IsSolution true x (.endOrBadStep v.owner) := by
  cases v with
  | original u => exact ((originalValue_lt_last x u).ne top).elim
  | tail u p => exact ((active_tail_iff x u p).mp live).1.1

def recoverDuplicate (v w : Vertex) : UniqueForwardEOPL.Answer :=
  match v, w with
  | .tail u _, _ | _, .tail u _ => .endOrBadStep u
  | .original u, .original z => .overlappingPotentials u z

theorem duplicate_recovers {x : Instance} {v w : Vertex} (left : active x v = true) (right : active x w = true)
    (distinct : v ≠ w) (same : v.value x = w.value x) :
    UniqueForwardEOPL.IsSolution true x (recoverDuplicate v w) := by
  cases v with
  | tail u p => exact ((active_tail_iff x u p).mp left).1.1
  | original u =>
    cases w with
    | tail z p => exact ((active_tail_iff x z p).mp right).1.1
    | original z =>
      obtain ⟨⟨valid, wu⟩, au⟩ := (active_original_iff x u).mp left
      obtain ⟨⟨_, wz⟩, az⟩ := (active_original_iff x z).mp right
      have different : u ≠ z := fun equal => distinct (congrArg Vertex.original equal)
      have value : x.value u = x.value z := same
      simp [recoverDuplicate, UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, valid,
        wu, wz, au, az, different, value]

end TFNP.ForwardLinePadding
