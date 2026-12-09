import TFNP.Problems.SinkOfDag
import TFNP.Reductions.EndOfLineToStrongSperner.IndexedLine
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.DagNetwork

/-! # Interpret the SinkOfDag circuit on its finite binary vertex set -/

namespace TFNP.PathCompression

open PlanarPath

def dagIndexing (x : SinkOfDag.Instance) : EndOfLine.Instance := ⟨x.successor,x.successor⟩

abbrev dagVertexCount (x : SinkOfDag.Instance) := vertexCount (dagIndexing x)

def dagBitsAt (x : SinkOfDag.Instance) (v : Nat) : Bits := bitsAt (dagIndexing x) v

def dagVertexNext (x : SinkOfDag.Instance) (v : Nat) : Nat := vertexNext (dagIndexing x) v

theorem dagBitsAt_width (x : SinkOfDag.Instance) (v : Nat) :
    (dagBitsAt x v).length = x.successor.inputWidth := bitsAt_width (dagIndexing x) v

theorem dagBitsAt_zero (x : SinkOfDag.Instance) : dagBitsAt x 0 = x.start := bitsAt_zero (dagIndexing x)

theorem dagVertexNext_correct (x : SinkOfDag.Instance) (valid : x.valid = true) (v : Nat) :
    dagVertexNext x v < dagVertexCount x ∧ dagBitsAt x (dagVertexNext x v) = x.successor.eval (dagBitsAt x v) := by
  have width : (x.successor.eval (dagBitsAt x v)).length = (dagIndexing x).successor.inputWidth :=
    x.successor_length valid (dagBitsAt x v)
  exact ⟨readSlot_bound (dagIndexing x) _ width,bitsAt_read (dagIndexing x) _ width⟩

def indexedDagNext (x : SinkOfDag.Instance) (valid : x.valid = true) (v : Fin (dagVertexCount x)) :
    Option (Fin (dagVertexCount x)) :=
  if x.hasEdge (dagBitsAt x v.val) then some ⟨dagVertexNext x v.val,(dagVertexNext_correct x valid v.val).1⟩
  else none

def indexedDag (x : SinkOfDag.Instance) (valid : x.valid = true) : Dag (dagVertexCount x) where
  next := indexedDagNext x valid
  rank v := x.value (dagBitsAt x v.val)
  increases a b edge := by
    unfold indexedDagNext at edge
    split at edge
    · rename_i hasEdge
      obtain rfl := Option.some.inj edge
      rw [(dagVertexNext_correct x valid a.val).2]
      exact of_decide_eq_true hasEdge
    · contradiction

def indexedDagSeed (x : SinkOfDag.Instance) : Fin (dagVertexCount x) :=
  ⟨0,by unfold dagVertexCount; rw [vertexCount_eq]; exact Nat.two_pow_pos _⟩

def indexedDagCap (x : SinkOfDag.Instance) : Nat := 2^x.potential.outputWidth

theorem indexedDag_bounded (x : SinkOfDag.Instance) (valid : x.valid = true) (v : Fin (dagVertexCount x)) :
    (indexedDag x valid).rank v ≤ indexedDagCap x := by
  change LocalOpt.unsigned (x.potential.eval (dagBitsAt x v.val)) ≤ _
  have bound := LocalOpt.unsigned_lt_pow (x.potential.eval (dagBitsAt x v.val))
  rw [x.potential.eval_length] at bound
  exact bound.le

theorem stoppedIndexedDag (x : SinkOfDag.Instance) (valid : x.valid = true)
    (stopped : (indexedDag x valid).next (indexedDagSeed x) = none) : SinkOfDag.IsSolution x .stoppedStart := by
  have dead : x.hasEdge x.start = false := by
    apply Bool.eq_false_iff.mpr
    intro edge
    change indexedDagNext x valid (indexedDagSeed x) = none at stopped
    simp only [indexedDagNext,show dagBitsAt x (indexedDagSeed x).val = x.start from dagBitsAt_zero x,
      edge,↓reduceIte,reduceCtorEq] at stopped
  simp [SinkOfDag.IsSolution,SinkOfDag.check,valid,dead]

theorem indexedDagSink (x : SinkOfDag.Instance) (valid : x.valid = true) (p q : Fin (dagVertexCount x))
    (edge : (indexedDag x valid).next p = some q) (terminal : (indexedDag x valid).next q = none) :
    SinkOfDag.IsSolution x (.beforeSink (dagBitsAt x p.val)) := by
  change indexedDagNext x valid p = some q at edge
  unfold indexedDagNext at edge
  split at edge
  · rename_i advances
    obtain rfl := Option.some.inj edge
    have follows := (dagVertexNext_correct x valid p.val).2
    change indexedDagNext x valid ⟨dagVertexNext x p.val,_⟩ = none at terminal
    have dead : x.hasEdge (x.successor.eval (dagBitsAt x p.val)) = false := by
      apply Bool.eq_false_iff.mpr
      intro step
      unfold indexedDagNext at terminal
      simp only [follows,step,↓reduceIte,reduceCtorEq] at terminal
    simp [SinkOfDag.IsSolution,SinkOfDag.check,valid,dagBitsAt_width,advances,dead]
  · contradiction

end TFNP.PathCompression
