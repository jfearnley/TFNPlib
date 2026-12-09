import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.IncreasingGraph

/-! # Ready the metered source and recover ordinary endpoint witnesses -/

namespace TFNP.EndOfPotentialLine

open EndOfLineToLeaf (active incoming inverseAt)
open MeteredSubdivision

def checkMeteredSource (x : Instance) : Option Answer :=
  if !x.valid then some .invalidInstance
  else if !inverseAt x.line x.line.zero then some (.line x.line.zero)
  else if x.badPotential x.line.zero then some (.potential x.line.zero)
  else none

theorem checkMeteredSource_correct (x : Instance) (a : Answer) (returned : checkMeteredSource x = some a) :
    IsSolution x a := by
  unfold checkMeteredSource at returned
  split at returned
  · rename_i invalid
    obtain rfl := Option.some.inj returned
    exact invalid
  · rename_i ok
    have valid : x.valid = true := by
      cases h : x.valid
      · simp [h] at ok
      · rfl
    split at returned
    · rename_i failed
      obtain rfl := Option.some.inj returned
      have bad : inverseAt x.line x.line.zero = false := by simpa only [Bool.not_eq_true'] using failed
      exact Bool.and_eq_true_iff.mpr ⟨valid,EndOfLine.zero_of_failed_inverse x.line (x.valid_line valid) bad⟩
    · split at returned
      · rename_i bad
        obtain rfl := Option.some.inj returned
        have width : x.line.zero.length = x.line.successor.inputWidth := x.line.successor.zero_length
        change (x.valid && x.line.zero.length == x.line.successor.inputWidth && x.badPotential x.line.zero) = true
        simp [valid,width,bad]
      · contradiction

def meteredGraph (x : Instance) : PotentialGraph (Vertex Bits) := subdivide (increasingGraph x)

theorem meteredGraph_source (x : Instance) (ready : checkMeteredSource x = none) :
    let g := meteredGraph x
    let s := Vertex.original x.line.zero
    g.potential s = 0 ∧ g.prev s = none ∧ (g.next s).isSome = true := by
  have valid : x.valid = true := by
    cases h : x.valid
    · simp [checkMeteredSource,h] at ready
    · rfl
  have consistent : inverseAt x.line x.line.zero = true := by
    cases h : inverseAt x.line x.line.zero
    · simp [checkMeteredSource,valid,h] at ready
    · rfl
  have potential : x.badPotential x.line.zero = false := by
    cases h : x.badPotential x.line.zero
    · rfl
    · simp [checkMeteredSource,valid,consistent,h] at ready
  have source := EndOfLine.readySource x.line (x.valid_line valid) consistent
  have nextRise : x.value x.line.zero < x.value (x.line.successor.eval x.line.zero) := by
    by_contra stopped
    have data := source.1
    simp only [active,inverseAt,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne] at data
    have failed : x.badPotential x.line.zero = true := by
      simp [Instance.badPotential,Ne.symm data.1,data.2,Nat.le_of_not_gt stopped]
    rw [potential] at failed
    contradiction
  have initial := valid
  simp only [Instance.valid,Bool.and_eq_true,beq_iff_eq] at initial
  exact ⟨initial.2,by simp [meteredGraph,subdivide,directionPrev,increasingGraph,increasingPrev,source.2],
    by simp [meteredGraph,subdivide,directionNext,increasingGraph,increasingNext,source.1,nextRise]⟩

theorem meteredGraph_next_distance (x : Instance) (a b : Vertex Bits)
    (edge : (meteredGraph x).next a = some b) :
    (meteredGraph x).potential b = (meteredGraph x).potential a+1 :=
  unit_potential (increasingGraph x) a b edge

def vertexWires : Vertex Bits → Bits
  | .original bits | .between bits _ => bits

theorem meteredEndpoint_correct (x : Instance) (valid : x.valid = true) (v : Vertex Bits)
    (width : (vertexWires v).length = x.line.successor.inputWidth) (notSource : v ≠ .original x.line.zero)
    (terminal : ((meteredGraph x).next v).isSome ≠ ((meteredGraph x).prev v).isSome) :
    IsSolution x (readIncreasingEndpoint x (vertexWires v)) := by
  obtain ⟨b,rfl,broken⟩ := endpoint_recovers (increasingGraph x) v terminal
  have other : b ≠ x.line.zero := fun h => notSource (congrArg Vertex.original h)
  exact readIncreasingEndpoint_correct x valid b width other broken

ptime_compile checkMeteredSource

end TFNP.EndOfPotentialLine
