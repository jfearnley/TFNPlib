import TFNP.Problems.UniqueForwardEOPL
import TFNP.Reductions.UniqueForwardEOPLToUniqueForwardEOPLPlusOne.Meter
import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.PebbleSchedule

/-! # Vertices stored in a reversible pebbling configuration -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL

abbrev Pebbles := List (Option Bits)

def isVertexAt (x : Instance) (p : Nat) (v : Bits) : Bool :=
  v.length == x.successor.inputWidth && v != x.successor.eval v && x.value v == p

theorem isVertexAt_iff (x : Instance) (p : Nat) (v : Bits) : isVertexAt x p v = true ↔
    v.length = x.successor.inputWidth ∧ v ≠ x.successor.eval v ∧ x.value v = p := by
  simp [isVertexAt, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc]

def checkSlot (x : Instance) : Option Nat × Option Bits → Bool
  | (none, none) => true
  | (some p, some v) => isVertexAt x p v
  | _ => false

def checkPebbles (x : Instance) (p : List (Option Nat)) (v : Pebbles) : Bool :=
  p.length == v.length && (p.zip v).all (checkSlot x)

theorem checkPebbles_iff (x : Instance) (p : List (Option Nat)) (v : Pebbles) :
    checkPebbles x p v = true ↔ List.Forall₂ (fun a b => checkSlot x (a, b) = true) p v := by
  simp only [checkPebbles, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.forall₂_iff_zip]
  constructor
  · rintro ⟨width, slots⟩
    exact ⟨width, fun {_ _} h => slots _ h⟩
  · rintro ⟨width, slots⟩
    exact ⟨width, fun _ h => slots h⟩

theorem checkEmptyPebbles (x : Instance) (depth : Nat) :
    checkPebbles x (List.replicate depth none) (List.replicate depth none) = true := by
  apply (checkPebbles_iff _ _ _).mpr
  induction depth with
  | zero => exact .nil
  | succ depth ih => rw [List.replicate_succ, List.replicate_succ]; exact .cons rfl ih

/-- Read an occupied position. The start vertex at position zero is implicit. -/
def vertexAt (x : Instance) (p : List (Option Nat)) (v : Pebbles) (i : Nat) : Bits :=
  if i == 0 then x.successor.zero else ((v[p.idxOf (some i)]?).getD none).getD []

theorem vertexAt_occupied {x : Instance} {p : List (Option Nat)} {v : Pebbles} {i : Nat}
    (valid : checkPebbles x p v = true) (pos : i ≠ 0) (occupied : some i ∈ p) :
    isVertexAt x i (vertexAt x p v i) = true := by
  have related := (checkPebbles_iff _ _ _).mp valid
  have located := List.idxOf_lt_length_iff.mpr occupied
  have pEq := List.getElem_idxOf located
  have inV : p.idxOf (some i) < v.length := related.length_eq ▸ located
  have h := related.get located inV
  change checkSlot x (p[p.idxOf (some i)], v[p.idxOf (some i)]) = true at h
  rw [pEq] at h
  cases q : v[p.idxOf (some i)] with
  | none => simp [q, checkSlot] at h
  | some u => simpa [vertexAt, pos, List.getElem?_eq_getElem inV, q, checkSlot] using h

theorem initialVertex_at {x : Instance} (valid : x.valid = true) : isVertexAt x 0 x.successor.zero = true := by
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at valid
  exact (isVertexAt_iff _ _ _).mpr ⟨by simp [BooleanCircuit.zero, BooleanCircuit.inputWidth],
    valid.1.2.symm, valid.2⟩

theorem vertexAt_support {x : Instance} {p : List (Option Nat)} {v : Pebbles} {i : Nat}
    (valid : x.valid = true) (pebbles : checkPebbles x p v = true) (support : i = 0 ∨ some i ∈ p) :
    isVertexAt x i (vertexAt x p v i) = true := by
  by_cases zero : i = 0
  · subst i
    simpa only [vertexAt, beq_self_eq_true, ↓reduceIte] using initialVertex_at valid
  · exact vertexAt_occupied pebbles zero (support.resolve_left zero)

theorem collision {x : Instance} {p : Nat} {u v : Bits} (valid : x.valid = true)
    (hu : isVertexAt x p u = true) (hv : isVertexAt x p v = true) (ne : u ≠ v) :
    IsSolution true x (.overlappingPotentials u v) := by
  obtain ⟨wu, su, pu⟩ := (isVertexAt_iff _ _ _).mp hu
  obtain ⟨wv, sv, pv⟩ := (isVertexAt_iff _ _ _).mp hv
  simp [IsSolution, checkWith, valid, wu, wv, ne, su, sv, pu, pv]

end TFNP.ForwardLinePebbling
