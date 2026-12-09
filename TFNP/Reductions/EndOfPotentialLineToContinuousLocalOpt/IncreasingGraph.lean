import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.MeteredSubdivision
import TFNP.Reductions.EndOfLineToStrongSperner.LineEndpoints

/-! # The increasing subgraph of an EndOfPotentialLine instance -/

namespace TFNP.EndOfPotentialLine

open EndOfLineToLeaf (active incoming inverseAt)
open MeteredSubdivision

def increasingNext (input : Instance × Bits) : Option Bits :=
  let (x,v) := input
  let w := x.line.successor.eval v
  if active x.line v && x.value v < x.value w then some w else none

def increasingPrev (input : Instance × Bits) : Option Bits :=
  let (x,v) := input
  let w := x.line.predecessor.eval v
  if incoming x.line v && x.value w < x.value v then some w else none

theorem increasingNext_iff (x : Instance) (a b : Bits) :
    increasingNext (x,a) = some b ↔ x.line.successor.eval a = b ∧ x.line.predecessor.eval b = a ∧
      a ≠ b ∧ x.value a < x.value b := by
  unfold increasingNext
  dsimp only
  split
  · rename_i accepted
    simp only [active,inverseAt,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,
      decide_eq_true_eq] at accepted
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact ⟨rfl,accepted.1.2,Ne.symm accepted.1.1,accepted.2⟩
    · exact fun h => congrArg some h.1
  · rename_i rejected
    simp only [reduceCtorEq,false_iff]
    rintro ⟨rfl,back,different,rise⟩
    apply rejected
    simp [active,inverseAt,back,Ne.symm different,rise]

theorem increasingPrev_iff (x : Instance) (a b : Bits) :
    increasingPrev (x,b) = some a ↔ x.line.successor.eval a = b ∧ x.line.predecessor.eval b = a ∧
      a ≠ b ∧ x.value a < x.value b := by
  unfold increasingPrev
  dsimp only
  split
  · rename_i accepted
    simp only [incoming,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne,
      decide_eq_true_eq] at accepted
    constructor
    · intro h
      obtain rfl := Option.some.inj h
      exact ⟨accepted.1.2,rfl,accepted.1.1,accepted.2⟩
    · exact fun h => congrArg some h.2.1
  · rename_i rejected
    simp only [reduceCtorEq,false_iff]
    rintro ⟨forward,rfl,different,rise⟩
    apply rejected
    simp [incoming,forward,different,rise]

def increasingGraph (x : Instance) : PotentialGraph Bits where
  next v := increasingNext (x,v)
  prev v := increasingPrev (x,v)
  potential := x.value
  inv a b := (increasingNext_iff x a b).trans (increasingPrev_iff x a b).symm
  increase a b h := ((increasingNext_iff x a b).mp h).2.2.2

def readIncreasingEndpoint (x : Instance) (v : Bits) : Answer :=
  if x.badPotential v then .potential v
  else if x.badPotential (x.line.predecessor.eval v) then .potential (x.line.predecessor.eval v)
  else .line v

private theorem predecessorWidth (x : Instance) (valid : x.valid = true) (w : Bits) :
    (x.line.predecessor.eval w).length = x.line.successor.inputWidth := by
  have line := x.valid_line valid
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq] at line
  rw [x.line.predecessor.eval_length]
  exact line.1.1.1.2.2.symm.trans line.1.1.2.symm

theorem readIncreasingEndpoint_correct (x : Instance) (valid : x.valid = true) (v : Bits)
    (width : v.length = x.line.successor.inputWidth) (other : v ≠ x.line.zero)
    (endpoint : (increasingNext (x,v)).isSome ≠ (increasingPrev (x,v)).isSome) :
    IsSolution x (readIncreasingEndpoint x v) := by
  let predecessor := x.line.predecessor.eval v
  unfold readIncreasingEndpoint
  split
  · rename_i bad
    simp [IsSolution,check,valid,width,bad]
  · rename_i nextOK
    split
    · rename_i bad
      simp [IsSolution,check,valid,predecessorWidth x valid v,bad]
    · rename_i previousOK
      have outgoingEq : (increasingNext (x,v)).isSome = active x.line v := by
        by_cases existsOut : active x.line v = true
        · have rise : x.value v < x.value (x.line.successor.eval v) := by
            simp only [active,inverseAt,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
              at existsOut
            by_contra no
            apply nextOK
            simp [Instance.badPotential,Ne.symm existsOut.1,existsOut.2,Nat.le_of_not_gt no]
          simp [increasingNext,existsOut,rise]
        · simp [increasingNext,existsOut]
      have incomingEq : (increasingPrev (x,v)).isSome = incoming x.line v := by
        by_cases existsIn : incoming x.line v = true
        · have rise : x.value predecessor < x.value v := by
            simp only [incoming,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
              at existsIn
            by_contra no
            apply previousOK
            have inv : x.line.predecessor.eval (x.line.successor.eval predecessor) = predecessor := by
              have successor : x.line.successor.eval predecessor = v := existsIn.2
              rw [successor]
            simpa [Instance.badPotential,predecessor,existsIn.2,existsIn.1,inv] using Nat.le_of_not_gt no
          simp [increasingPrev,existsIn,rise,predecessor]
        · simp [increasingPrev,existsIn]
      have deg : active x.line v ≠ incoming x.line v := by simpa only [outgoingEq,incomingEq] using endpoint
      have witness := EndOfLine.solution_of_retained_endpoint x.line v (x.valid_line valid) width other deg
      exact Bool.and_eq_true_iff.mpr ⟨valid,witness⟩

ptime_compile increasingNext
ptime_compile increasingPrev
ptime_compile readIncreasingEndpoint

end TFNP.EndOfPotentialLine
