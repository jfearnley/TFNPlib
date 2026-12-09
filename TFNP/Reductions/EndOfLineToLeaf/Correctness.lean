import TFNP.Problems.EndOfLine
import TFNP.Problems.Leaf

/-!
# Subdividing a directed line into an undirected graph

A kept edge from `v` to `S(v)` passes through the tagged midpoint for
`v`. Genuine midpoints have degree two. The original vertices have degree
equal to the sum of their kept indegree and outdegree.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP.EndOfLineToLeaf

def inverseAt (x : EndOfLine.Instance) (v : Bits) : Bool :=
  x.predecessor.eval (x.successor.eval v) == v

def active (x : EndOfLine.Instance) (v : Bits) : Bool :=
  !(x.successor.eval v == v) && inverseAt x v

def firstNeighbor (x : EndOfLine.Instance) : Bits → Bits
  | [] => []
  | tag :: v => (!(tag && active x v)) :: v

def secondNeighbor (x : EndOfLine.Instance) : Bits → Bits
  | [] => []
  | false :: v => true :: x.predecessor.eval v
  | true :: v => if active x v then false :: x.successor.eval v else true :: v

def incoming (x : EndOfLine.Instance) (v : Bits) : Bool :=
  !(x.predecessor.eval v == v) && x.successor.eval (x.predecessor.eval v) == v

/-- The neighbor lists, read through the circuit builder's evaluation equations. -/
structure Layout (x : EndOfLine.Instance) (target : Leaf.Instance) : Prop where
  first : ∀ tag v, v.length = x.successor.inputWidth →
    target.first.eval (tag :: v) = firstNeighbor x (tag :: v)
  second : ∀ tag v, v.length = x.successor.inputWidth →
    target.second.eval (tag :: v) = secondNeighbor x (tag :: v)
  firstValid : target.first.validSelfMap = true
  secondValid : target.second.validSelfMap = true
  firstWidth : target.first.inputWidth = x.successor.inputWidth + 1
  secondWidth : target.second.inputWidth = x.successor.inputWidth + 1

private theorem successor_length (x : EndOfLine.Instance) (valid : x.valid = true) (v : Bits) :
    (x.successor.eval v).length = x.successor.inputWidth := by
  simp only [EndOfLine.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true,
    beq_iff_eq] at valid
  exact (x.successor.eval_length v).trans valid.1.1.1.1.2.symm

private theorem predecessor_length (x : EndOfLine.Instance) (valid : x.valid = true) (v : Bits) :
    (x.predecessor.eval v).length = x.successor.inputWidth := by
  simp only [EndOfLine.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true,
    beq_iff_eq] at valid
  exact (x.predecessor.eval_length v).trans (valid.1.1.1.2.2.symm.trans valid.1.1.2.symm)

@[simp] private theorem sameTag (tag : Bool) (v w : Bits) :
    ((tag :: v) == (tag :: w)) = (v == w) := by cases tag <;> rfl

@[simp] private theorem falseTrueTag (v w : Bits) :
    ((false :: v) == (true :: w)) = false := rfl

@[simp] private theorem trueFalseTag (v w : Bits) :
    ((true :: v) == (false :: w)) = false := rfl

private theorem lists_at_original {x : EndOfLine.Instance} {target : Leaf.Instance}
    (layout : Layout x target) (v w : Bits) (hv : v.length = x.successor.inputWidth) :
    target.lists (false :: v) (true :: w) =
      (v == w || x.predecessor.eval v == w) := by
  simp [Leaf.Instance.lists, layout.first false v hv, layout.second false v hv,
    firstNeighbor, secondNeighbor]

private theorem lists_at_midpoint {x : EndOfLine.Instance} {target : Leaf.Instance}
    (layout : Layout x target) (v w : Bits) (hv : v.length = x.successor.inputWidth) :
    target.lists (true :: v) (false :: w) =
      (active x v && (v == w || x.successor.eval v == w)) := by
  cases h : active x v <;> simp [Leaf.Instance.lists, layout.first true v hv, layout.second true v hv,
    firstNeighbor, secondNeighbor, h]

theorem original_degree {x : EndOfLine.Instance} {target : Leaf.Instance}
    (valid : x.valid = true) (layout : Layout x target)
    (v : Bits) (hv : v.length = x.successor.inputWidth) :
    (target.neighbors (false :: v)).length =
      (if active x v then 1 else 0) + (if incoming x v then 1 else 0) := by
  have first : target.adjacent (false :: v) (true :: v) = active x v := by
    simp [Leaf.Instance.adjacent, lists_at_original layout v v hv,
      lists_at_midpoint layout v v hv]
  let w := x.predecessor.eval v
  have second : (target.adjacent (false :: v) (true :: w) && !((true :: v) == (true :: w))) =
      incoming x v := by
    have hw : w.length = x.successor.inputWidth := predecessor_length x valid v
    simp only [Leaf.Instance.adjacent, lists_at_original layout v w hv,
      lists_at_midpoint layout w v hw, falseTrueTag, sameTag, Bool.not_false, Bool.true_and]
    change ((v == w || w == w) && (active x w && (w == v || x.successor.eval w == v)) &&
      !(v == w)) = (!(w == v) && x.successor.eval w == v)
    by_cases same : w = v
    · simp [same]
    · have wv : (w == v) = false := beq_eq_false_iff_ne.mpr same
      have vw : (v == w) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      rw [wv, vw]
      by_cases pred : x.successor.eval w = v
      · have eval : (x.successor.eval w == v) = true := beq_iff_eq.mpr pred
        have step : active x w = true := by
          change (!(x.successor.eval w == w) && (x.predecessor.eval (x.successor.eval w) == w)) = true
          rw [pred]
          change (!(v == w) && (w == w)) = true
          simp [vw]
        simp [eval, step]
      · have eval : (x.successor.eval w == v) = false := beq_eq_false_iff_ne.mpr pred
        simp [eval]
  simp only [Leaf.Instance.neighbors, layout.first false v hv, layout.second false v hv,
    firstNeighbor, secondNeighbor, Bool.false_and, Bool.not_false, first]
  change ((if active x v then [true :: v] else []) ++
    (if target.adjacent (false :: v) (true :: w) && !((true :: v) == (true :: w))
      then [true :: w] else [])).length = _
  rw [second]
  cases active x v <;> cases incoming x v <;> rfl

theorem midpoint_degree_ne_one {x : EndOfLine.Instance} {target : Leaf.Instance}
    (valid : x.valid = true) (layout : Layout x target)
    (v : Bits) (hv : v.length = x.successor.inputWidth) :
    (target.neighbors (true :: v)).length ≠ 1 := by
  cases h : active x v with
  | false =>
    simp [Leaf.Instance.neighbors, Leaf.Instance.adjacent, layout.first true v hv,
      layout.second true v hv, firstNeighbor, secondNeighbor, h]
  | true =>
    have link := h
    simp only [active, inverseAt, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at link
    have distinct : x.successor.eval v ≠ v := by simpa using link.1
    have first : target.adjacent (true :: v) (false :: v) = true := by
      simp [Leaf.Instance.adjacent, lists_at_original layout v v hv,
        lists_at_midpoint layout v v hv, h]
    have second : target.adjacent (true :: v) (false :: x.successor.eval v) = true := by
      simp [Leaf.Instance.adjacent, lists_at_midpoint layout v (x.successor.eval v) hv,
        lists_at_original layout _ v (successor_length x valid v), h, link.2]
    simp [Leaf.Instance.neighbors, layout.first true v hv, layout.second true v hv,
      firstNeighbor, secondNeighbor, h, first, second, distinct.symm]

private theorem zero_of_layout {x : EndOfLine.Instance} {target : Leaf.Instance}
    (layout : Layout x target) : target.first.zero = false :: x.zero := by
  have width := layout.firstWidth
  change target.first.inputs.length = x.successor.inputs.length + 1 at width
  simp only [EndOfLine.Instance.zero, BooleanCircuit.zero, List.map_const', width]
  simpa only [Nat.succ_eq_add_one] using (List.replicate_succ (n := x.successor.inputs.length) (a := false))

theorem valid_of_layout {x : EndOfLine.Instance} {target : Leaf.Instance}
    (valid : x.valid = true) (start : inverseAt x x.zero = true) (layout : Layout x target) :
    target.valid = true := by
  have checks := valid
  simp only [EndOfLine.Instance.valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at checks
  have predZero := checks.1.2
  have succZero : x.successor.eval x.zero ≠ x.zero := by simpa using checks.2
  have zeroLength : x.zero.length = x.successor.inputWidth := x.successor.zero_length
  simp [Leaf.Instance.valid, layout.firstValid, layout.secondValid, layout.firstWidth,
    layout.secondWidth, zero_of_layout layout, original_degree valid layout _ zeroLength,
    active, start, succZero, incoming, predZero]


def recover (input : EndOfLine.Instance × Leaf.Answer) : EndOfLine.Answer :=
  let (x, answer) := input
  if x.valid then
    if inverseAt x x.zero then
      match answer with
      | .vertex (_ :: v) => .vertex v
      | _ => .vertex x.zero
    else .vertex x.zero
  else .invalidInstance

private theorem solution_of_degree {x : EndOfLine.Instance} (valid : x.valid = true)
    (v : Bits) (length : v.length = x.successor.inputWidth) (notStart : v ≠ x.zero)
    (degree : (if active x v then 1 else 0) + (if incoming x v then 1 else 0) = 1) :
    EndOfLine.IsSolution x (.vertex v) := by
  by_cases succ : x.predecessor.eval (x.successor.eval v) = v
  · by_cases pred : x.successor.eval (x.predecessor.eval v) = v
    · have step : x.successor.eval v = v ↔ x.predecessor.eval v = v := by
        constructor
        · intro eq
          simpa only [eq] using succ
        · intro eq
          simpa only [eq] using pred
      by_cases same : x.successor.eval v = v
      · simp [active, incoming, same, step.mp same] at degree
      · have other : x.predecessor.eval v ≠ v := fun eq => same (step.mpr eq)
        simp [active, inverseAt, incoming, succ, pred, same, other] at degree
    · simp [EndOfLine.IsSolution, EndOfLine.check, valid, length, notStart, pred]
  · simp [EndOfLine.IsSolution, EndOfLine.check, valid, length, succ]

theorem correct_of_layout (x : EndOfLine.Instance) (target : Leaf.Instance)
    (hard : x.valid = true → inverseAt x x.zero = true → Layout x target)
    (a : Leaf.Answer) (h : Leaf.IsSolution target a) :
    EndOfLine.IsSolution x (recover (x, a)) := by
  by_cases valid : x.valid = true
  · by_cases start : inverseAt x x.zero = true
    · have layout := hard valid start
      have targetValid := valid_of_layout valid start layout
      cases a with
      | invalidInstance => simp [Leaf.IsSolution, Leaf.check, targetValid] at h
      | vertex w =>
        simp only [Leaf.IsSolution, Leaf.check, Bool.and_eq_true, beq_iff_eq] at h
        have width : w.length = x.successor.inputWidth + 1 := h.1.1.2.trans layout.firstWidth
        cases w with
        | nil => simp at width
        | cons tag v =>
          have len : v.length = x.successor.inputWidth := by
            simpa only [List.length_cons, Nat.add_right_cancel_iff] using width
          cases tag with
          | false =>
            have diff : v ≠ x.zero := by
              intro eq
              have notStart : (false :: v == target.first.zero) = false := by
                simpa only [Bool.not_eq_true'] using h.1.2
              simp [zero_of_layout layout, eq] at notStart
            have degree := (original_degree valid layout v len).symm.trans h.2
            simpa only [recover, valid, start, ↓reduceIte] using
              solution_of_degree valid v len diff degree
          | true => exact (midpoint_degree_ne_one valid layout v len h.2).elim
    · have bad : x.predecessor.eval (x.successor.eval x.zero) ≠ x.zero := by
        simpa [inverseAt] using start
      have len : x.zero.length = x.successor.inputWidth := x.successor.zero_length
      simp [recover, valid, start, EndOfLine.IsSolution, EndOfLine.check, bad, len]
  · simp [recover, valid, EndOfLine.IsSolution, EndOfLine.check]

end TFNP.EndOfLineToLeaf
