import TFNP.Problems.CircuitFlip
import TFNP.Problems.LocalOpt

/-!
# CircuitFlip cost for a LocalOpt instance

One bit selects the active copy of the state. The high output bits are its
cost, and the low output bits mark where the other copy disagrees with its
successor. Each disagreement can be repaired in one flip. Once the copies
encode a descending edge, flipping the selector strictly lowers the cost.
-/

namespace TFNP.LocalOptToCircuitFlip

open PTime PTime.Encoding
open LocalOpt (unsigned unsigned_lt_pow unsigned_append)
open CircuitFlip (neighbors)

def mismatch : Bits → Bits → Bits
  | a :: as, b :: bs => (a != b) :: mismatch as bs
  | _, _ => []

theorem mismatch_length (a b : Bits) (w : a.length = b.length) :
    (mismatch a b).length = a.length := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons bit a ih =>
    cases b with
    | nil => simp at w
    | cons other b =>
      change (mismatch a b).length + 1 = a.length + 1
      exact congrArg (· + 1) (ih b (Nat.succ.inj w))

theorem mismatch_descent (a b : Bits) (width : a.length = b.length) (distinct : a ≠ b) :
    ∃ c ∈ neighbors a, unsigned (mismatch c b) < unsigned (mismatch a b) := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons first a ih =>
    cases b with
    | nil => simp at width
    | cons second b =>
      by_cases same : first = second
      · subst second
        have tailDistinct : a ≠ b := by intro h; subst b; exact distinct rfl
        obtain ⟨c, seen, lower⟩ := ih b (Nat.succ.inj width) tailDistinct
        exact ⟨first :: c, by simp [neighbors, seen], by simpa [mismatch] using lower⟩
      · refine ⟨(!first) :: a, by simp [neighbors], ?_⟩
        cases first <;> cases second <;>
          simp_all [mismatch, LocalOpt.unsigned_cons_true]

theorem neighbors_append_left (left right v : Bits) (h : v ∈ neighbors left) :
    v ++ right ∈ neighbors (left ++ right) := by
  induction left generalizing v with
  | nil => simp [neighbors] at h
  | cons b left ih =>
    simp only [neighbors, List.mem_cons, List.mem_map] at h
    obtain rfl | ⟨tail, seen, rfl⟩ := h
    · simp [neighbors]
    · simp [neighbors, ih _ seen]

theorem neighbors_append_right (left right v : Bits) (h : v ∈ neighbors right) :
    left ++ v ∈ neighbors (left ++ right) := by
  induction left with
  | nil => exact h
  | cons b left ih => simp [neighbors, ih]

def inputAxes (x : LocalOpt.Instance) : List Unit := () :: x.next.inputs ++ x.next.inputs

def outputAxes (x : LocalOpt.Instance) : List Unit := x.cost.outputs.map (fun _ => ()) ++ x.next.inputs

def active (input : LocalOpt.Instance × Bits) : Bits :=
  let (x, v) := input
  if v.headD false then v.tail.drop x.next.inputWidth else v.tail.take x.next.inputWidth

def inactive (x : LocalOpt.Instance) (v : Bits) : Bits :=
  if v.headD false then v.tail.take x.next.inputWidth else v.tail.drop x.next.inputWidth

def program (input : LocalOpt.Instance × Bits) : Bits :=
  let (x, v) := input
  let a := active input
  let b := inactive x v
  let target := if x.valid then x.next.eval a else b
  x.cost.eval a ++ mismatch b target

theorem program_length (x : LocalOpt.Instance) (v : Bits)
    (width : v.length = (inputAxes x).length) : (program (x, v)).length = (outputAxes x).length := by
  cases v with
  | nil => simp [inputAxes] at width
  | cons phase v =>
    have vWidth : v.length = x.next.inputWidth + x.next.inputWidth := by
      simpa [inputAxes, BooleanCircuit.inputWidth] using Nat.succ.inj width
    have takes : (v.take x.next.inputWidth).length = x.next.inputWidth := by
      rw [List.length_take, vWidth, Nat.min_eq_left (Nat.le_add_right ..)]
    have drops : (v.drop x.next.inputWidth).length = x.next.inputWidth := by
      rw [List.length_drop, vWidth]; omega
    have bWidth : (inactive x (phase :: v)).length = x.next.inputWidth := by
      cases phase
      · simpa [inactive] using drops
      · simpa [inactive] using takes
    have targetWidth : (if x.valid then x.next.eval (active (x, phase :: v)) else inactive x (phase :: v)).length =
        x.next.inputWidth := by
      split
      · rename_i valid
        have self := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
        rw [BooleanCircuit.eval_length]
        exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp self).2).symm
      · exact bWidth
    unfold program outputAxes
    dsimp only
    rw [List.length_append, BooleanCircuit.eval_length, mismatch_length _ _ (bWidth.trans targetWidth.symm), bWidth]
    simp [BooleanCircuit.outputWidth, BooleanCircuit.inputWidth]

theorem cost_append_lt {a b c d : Bits} (w : b.length = d.length) (lower : unsigned a < unsigned c) :
    unsigned (a ++ b) < unsigned (c ++ d) := by
  rw [unsigned_append, unsigned_append, w]
  have room := unsigned_lt_pow b
  rw [w] at room
  have high := Nat.mul_le_mul_left (2 ^ d.length) (Nat.succ_le_of_lt lower)
  rw [Nat.mul_succ] at high
  omega

ptime_compile inputAxes
ptime_compile outputAxes
ptime_compile active
ptime_compile program

end TFNP.LocalOptToCircuitFlip
