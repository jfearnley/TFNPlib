import TFNP.Problems.Tucker
import TFNP.Reductions.ConsensusHalvingToTucker.Paint
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-!
# Label a Tucker vertex by the largest valuation imbalance

Map integer grid coordinates to signed mesh endpoints. Label the resulting
partition by the first agent with maximum absolute imbalance, using the
sign of that imbalance. At zero, choose the sign of the first interval.

## References

Deligkas, Filos-Ratsikas and Hollender, Proposition 3.2 of
[Two's Company, Three's a Crowd: Consensus-Halving for a Constant Number of Agents](https://arxiv.org/pdf/2007.15125#page=15).
-/

namespace TFNP.ConsensusHalving

open PTime.Encoding
open Kuhn (writeSlot)

def densityBound (x : Instance) : Nat :=
  x.agents.foldl (fun total agent => agent.foldl (fun acc b => acc + b.density.numerator.natAbs) total) 0

def mesh (x : Instance) : Nat := 1 + 2 * x.agents.length * densityBound x * x.epsilon.denominator

def gridBounds (x : Instance) : List Nat :=
  let upper := 2 * mesh x
  x.agents.map fun _ => upper

def gridShape (x : Instance) : Tucker.Instance := ⟨gridBounds x, ⟨[], [], []⟩⟩

def commands (x : Instance) (wires : Bits) : List Int :=
  let middle := Int.ofNat (mesh x)
  (Tucker.coordinates (gridShape x) wires).map fun k => Int.ofNat k - middle

def imbalancePartition (x : Instance) (wires : Bits) : PrefixPartition :=
  prefixPartition (mesh x, commands x wires)

def recoverCuts (input : Instance × Bits) : List Rational :=
  prefixCuts (mesh input.1, commands input.1 input.2)

private def absolute (r : Rational) : Rational := ⟨Int.ofNat r.numerator.natAbs, r.denominator⟩

def signedDifference (agent : Agent) (positive : Bool) (points : List Rational) : Rational :=
  let d := difference agent points
  if positive then d else d.negate

def chooseLabel (input : List Agent × Bool × List Rational) : Nat × Bool :=
  let (agents, positive, cuts) := input
  let selected := agents.foldl (fun (state : Nat × Nat × Rational) agent =>
    let candidate := signedDifference agent positive cuts
    if (absolute candidate).le (absolute state.2.2) then (state.1 + 1, state.2.1, state.2.2)
    else (state.1 + 1, state.1, candidate)) (0, 0, Rational.zero)
  let d := selected.2.2
  (selected.2.1, if d.numerator == 0 then positive else decide (0 < d.numerator))

def labelBits (input : Instance × Bits) : Bits :=
  let (x, wires) := input
  let partition := imbalancePartition x wires
  let cuts := partition.cuts.map fun k => (⟨Int.ofNat k, mesh x⟩ : Rational)
  let (index, sign) := chooseLabel (x.agents, partition.firstSign, cuts)
  match x.agents with
  | [] => []
  | _ :: rest => sign :: ((writeSlot (rest.map (fun _ => ()), index)).reverse.map fun b => b != sign)

theorem labelBits_length (x : Instance) (w : Bits) : (labelBits (x, w)).length = x.agents.length := by
  cases x with
  | mk agents epsilon =>
    cases agents <;> simp [labelBits, Kuhn.writeSlot_eq]

theorem command_count (x : Instance) (w : Bits) : (commands x w).length = x.agents.length := by
  simp [commands, Tucker.coordinates, gridShape, gridBounds]

theorem recoverCuts_count (x : Instance) (w : Bits) : (recoverCuts (x, w)).length ≤ x.agents.length :=
  (prefixCuts_count _ _).trans_eq (command_count x w)

theorem recoverCuts_ordered (x : Instance) (w : Bits) : orderedCuts Rational.zero (recoverCuts (x, w)) = true :=
  prefixCuts_ordered _ (by simp [mesh]) _

ptime_compile recoverCuts
ptime_compile labelBits

end TFNP.ConsensusHalving
