import TFNP.Data.Circuit.Unsigned
import TFNP.Problems.Leaf

/-!
# Assigning Leaf neighbors to the two ports of a Tucker grid vertex

In the tiling construction, a vertex region has an outbound and an inbound port.
The lower-numbered neighbor uses the outbound port. The higher-numbered neighbor,
when present, uses the inbound port. An exposed inbound port identifies a leaf
other than the distinguished starting vertex.

## References

Aisenberg, Bonet and Buss, Section 2 of
[2-D Tucker is PPA complete](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TuckerPPA/).
-/

namespace TFNP.LeafToTwoDimensionalTucker

open PTime.Encoding
open LocalOpt (unsigned)

inductive Port where
  | outbound
  | inbound
  deriving DecidableEq, Repr, BinaryEncoding

def orderedNeighbors (x : Leaf.Instance) (v : Bits) : Option Bits × Option Bits :=
  match x.neighbors v with
  | [] => (none, none)
  | [first] => (some first, none)
  | first :: second :: _ =>
    if unsigned first ≤ unsigned second then (some first, some second) else (some second, some first)

def portNeighbor (x : Leaf.Instance) (v : Bits) : Port → Option Bits
  | .outbound => (orderedNeighbors x v).1
  | .inbound => (orderedNeighbors x v).2

theorem orderedNeighbors_matches (x : Leaf.Instance) (v : Bits) :
    ((orderedNeighbors x v).1.toList ++ (orderedNeighbors x v).2.toList).Perm (x.neighbors v) := by
  have limit := x.neighbors_length_le v
  cases eq : x.neighbors v with
  | nil => simp [orderedNeighbors, eq]
  | cons a tail =>
    cases tail with
    | nil => simp [orderedNeighbors, eq]
    | cons b tail =>
      have rest : tail = [] := by
        rw [eq] at limit
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at limit
        omega
      subst tail
      by_cases order : unsigned a ≤ unsigned b
      · simp [orderedNeighbors, eq, order]
      · simp [orderedNeighbors, eq, order, List.Perm.swap]

theorem portNeighbor_mem_iff (x : Leaf.Instance) (v w : Bits) :
    (portNeighbor x v .outbound = some w ∨ portNeighbor x v .inbound = some w) ↔
      x.adjacent v w = true := by
  rw [← x.mem_neighbors, ← (orderedNeighbors_matches x v).mem_iff]
  simp only [portNeighbor, List.mem_append, Option.mem_toList]

theorem portNeighbor_width {x : Leaf.Instance} {v w : Bits} {p : Port}
    (valid : x.valid = true) (neighbor : portNeighbor x v p = some w) : w.length = x.first.inputWidth := by
  have edge : x.adjacent v w = true := (portNeighbor_mem_iff x v w).mp (by cases p <;> simp_all)
  simp only [Leaf.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  simp only [Leaf.Instance.adjacent, Leaf.Instance.lists, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at edge
  rcases edge.1.2 with first | second
  · rw [← first, BooleanCircuit.eval_length, ← valid.1.1.1.2]
  · rw [← second, BooleanCircuit.eval_length, ← valid.1.1.2.2, ← valid.1.2]

theorem portNeighbors_distinct (x : Leaf.Instance) (v : Bits) {w z : Bits}
    (outbound : portNeighbor x v .outbound = some w) (inbound : portNeighbor x v .inbound = some z) : w ≠ z := by
  have distinct := (orderedNeighbors_matches x v).nodup_iff.mpr (x.neighbors_nodup v)
  change (orderedNeighbors x v).1 = some w at outbound
  change (orderedNeighbors x v).2 = some z at inbound
  simp only [outbound, inbound, Option.toList_some, List.cons_append, List.nil_append, List.nodup_cons,
    List.mem_singleton] at distinct
  exact distinct.1

/-- On an edge, return the port at the first endpoint used by the second endpoint. -/
def portFor (x : Leaf.Instance) (v w : Bits) : Port :=
  if portNeighbor x v .outbound == some w then .outbound else .inbound

theorem portFor_selects (x : Leaf.Instance) {v w : Bits} (edge : x.adjacent v w = true) :
    portNeighbor x v (portFor x v w) = some w := by
  have ports := (portNeighbor_mem_iff x v w).mpr edge
  by_cases first : portNeighbor x v .outbound = some w
  · simp [portFor, first]
  · simpa [portFor, first] using ports.resolve_left first

theorem portFor_unique (x : Leaf.Instance) (v w : Bits) (port : Port)
    (uses : portNeighbor x v port = some w) : portFor x v w = port := by
  cases port with
  | outbound => simp [portFor, uses]
  | inbound =>
    have other : portNeighbor x v .outbound ≠ some w := by
      intro twice
      exact (portNeighbors_distinct x v twice uses) rfl
    simp [portFor, other]

theorem portNeighbor_has_outbound {x : Leaf.Instance} {v w : Bits} {port : Port}
    (connected : portNeighbor x v port = some w) : (portNeighbor x v .outbound).isSome = true := by
  cases port with
  | outbound => simp [connected]
  | inbound =>
    cases eq : x.neighbors v with
    | nil => simp [portNeighbor, orderedNeighbors, eq] at connected
    | cons a tail =>
      cases tail with
      | nil => simp [portNeighbor, orderedNeighbors, eq] at connected
      | cons b rest => by_cases order : unsigned a ≤ unsigned b <;> simp [portNeighbor, orderedNeighbors, eq, order]

/-- The leaf solution encoded by a vertex's exposed inbound port. -/
def exposedInbound (x : Leaf.Instance) (v : Bits) : Bool :=
  v.length == x.first.inputWidth && !(v == x.first.zero) &&
    (portNeighbor x v .outbound).isSome && (portNeighbor x v .inbound).isNone

theorem exposedInbound_iff (x : Leaf.Instance) (valid : x.valid = true) (v : Bits) :
    exposedInbound x v = true ↔ Leaf.IsSolution x (.vertex v) := by
  have same := (orderedNeighbors_matches x v).length_eq
  change ((portNeighbor x v .outbound).toList ++ (portNeighbor x v .inbound).toList).length = _ at same
  have paired : ∀ w, portNeighbor x v .inbound = some w → (portNeighbor x v .outbound).isSome = true :=
    fun _ connected => portNeighbor_has_outbound connected
  simp only [exposedInbound, Leaf.IsSolution, Leaf.check, valid, Bool.true_and, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true']
  cases o : portNeighbor x v .outbound <;> cases i : portNeighbor x v .inbound <;> simp_all <;> omega

end TFNP.LeafToTwoDimensionalTucker
