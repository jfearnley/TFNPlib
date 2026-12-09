import TFNP.Reductions.EndOfLineToStrongSperner.IndexedLine
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.PathCompression

/-! # Remove the zero hole from the EndOfLine inverse equations -/

namespace TFNP.PathCompression

open PlanarPath

def lineHoles (x : EndOfLine.Instance) : Nat := vertexCount x-1

theorem lineHoles_succ (x : EndOfLine.Instance) : lineHoles x+1 = vertexCount x := by
  have positive : 0 < vertexCount x := vertexCount_eq x ▸ Nat.two_pow_pos _
  unfold lineHoles
  omega

def lineNext (x : EndOfLine.Instance) (i : Fin (lineHoles x+1)) : Option (Fin (lineHoles x)) :=
  let j := vertexNext x i.val
  if h : 0 < j ∧ j < vertexCount x ∧ vertexPrev x j = i.val then
    some ⟨j-1,by have h' := lineHoles_succ x; omega⟩
  else none

def linePrev (x : EndOfLine.Instance) (h : Fin (lineHoles x)) : Option (Fin (lineHoles x+1)) :=
  let j := h.val+1
  let i := vertexPrev x j
  if valid : i < vertexCount x ∧ vertexNext x i = j then
    some ⟨i,(lineHoles_succ x).symm ▸ valid.1⟩
  else none

theorem lineNext_iff (x : EndOfLine.Instance) (i : Fin (lineHoles x+1)) (h : Fin (lineHoles x)) :
    lineNext x i = some h ↔ vertexNext x i.val = h.val+1 ∧ vertexPrev x (h.val+1) = i.val := by
  let j := vertexNext x i.val
  have fit : h.val+1 < vertexCount x := by have := h.isLt; rw [← lineHoles_succ]; omega
  unfold lineNext
  change (if test : 0 < j ∧ j < vertexCount x ∧ vertexPrev x j = i.val then some _ else none) = some h ↔ _
  split
  · rename_i test
    simp only [Option.some.injEq,Fin.ext_iff]
    change j-1 = h.val ↔ j = h.val+1 ∧ vertexPrev x (h.val+1) = i.val
    constructor
    · intro equal
      have jIs : j = h.val+1 := by omega
      exact ⟨jIs,jIs ▸ test.2.2⟩
    · intro equal
      omega
  · rename_i missed
    constructor
    · intro h
      cases h
    · rintro ⟨eq,back⟩
      change j = h.val+1 at eq
      exact (missed ⟨by omega,eq.symm ▸ fit,eq.symm ▸ back⟩).elim

theorem linePrev_iff (x : EndOfLine.Instance) (i : Fin (lineHoles x+1)) (h : Fin (lineHoles x)) :
    linePrev x h = some i ↔ vertexNext x i.val = h.val+1 ∧ vertexPrev x (h.val+1) = i.val := by
  let j := h.val+1
  let p := vertexPrev x j
  have fit : i.val < vertexCount x := lineHoles_succ x ▸ i.isLt
  unfold linePrev
  change (if test : p < vertexCount x ∧ vertexNext x p = j then some _ else none) = some i ↔ _
  split
  · rename_i test
    simp only [Option.some.injEq,Fin.ext_iff]
    change p = i.val ↔ vertexNext x i.val = j ∧ p = i.val
    exact ⟨fun e => ⟨e ▸ test.2,e⟩,And.right⟩
  · rename_i missed
    constructor
    · intro h
      cases h
    · rintro ⟨fw,eq⟩
      change p = i.val at eq
      exact (missed ⟨eq.symm ▸ fit,eq.symm ▸ fw⟩).elim

def fromLine (x : EndOfLine.Instance) : Matching (lineHoles x) :=
  ⟨lineNext x,linePrev x,fun i h => (lineNext_iff x i h).trans (linePrev_iff x i h).symm⟩

theorem missingLineNext (x : EndOfLine.Instance) (valid : x.valid = true) (i : Fin (lineHoles x+1))
    (missing : lineNext x i = none) : EndOfLine.IsSolution x (.vertex (bitsAt x i.val)) := by
  let j := vertexNext x i.val
  let b := bitsAt x i.val
  have next := indexedSuccessor x valid i.val
  have back := indexedPredecessor x valid j
  have broken : x.predecessor.eval (x.successor.eval b) ≠ b := by
    intro restored
    rw [← next.1,← back.1] at restored
    have recovered := congrArg Kuhn.readSlot restored
    rw [read_bitsAt _ _ back.2,read_bitsAt _ _ (lineHoles_succ x ▸ i.isLt)] at recovered
    have nonzero : j ≠ 0 := by
      intro zero
      have facts := valid
      simp only [EndOfLine.Instance.valid,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne] at facts
      have gotZero : b = x.zero := by
        rw [← restored]
        rw [back.1,zero,bitsAt_zero,facts.1.2]
      have invalid : x.successor.eval x.zero = x.zero := calc
        x.successor.eval x.zero = x.successor.eval b := congrArg x.successor.eval gotZero.symm
        _ = bitsAt x j := next.1.symm
        _ = x.zero := zero.symm ▸ bitsAt_zero x
      exact facts.2 invalid
    have count := lineHoles_succ x
    have inBounds : j-1 < lineHoles x := by have fits : j < vertexCount x := next.2; omega
    let hole : Fin (lineHoles x) := ⟨j-1,inBounds⟩
    have holeEq : hole.val+1 = j := by change j-1+1 = j; omega
    have chosen := (lineNext_iff x i hole).mpr ⟨holeEq.symm,by rw [holeEq]; exact recovered⟩
    rw [missing] at chosen
    cases chosen
  have width := bitsAt_width x i.val
  simp [EndOfLine.IsSolution,EndOfLine.check,b,valid,broken,width]

theorem missingLinePrev (x : EndOfLine.Instance) (valid : x.valid = true) (h : Fin (lineHoles x))
    (missing : linePrev x h = none) : EndOfLine.IsSolution x (.vertex (bitsAt x (h.val+1))) := by
  let j := h.val+1
  let b := bitsAt x j
  let p := vertexPrev x j
  have prev := indexedPredecessor x valid j
  have next := indexedSuccessor x valid p
  have jFit : j < vertexCount x := by have := h.isLt; rw [← lineHoles_succ]; unfold j; omega
  have other : b ≠ x.zero := by
    intro equal
    have read := congrArg Kuhn.readSlot equal
    rw [← bitsAt_zero x,read_bitsAt _ _ jFit,read_bitsAt _ _ (vertexCount_eq x ▸ Nat.two_pow_pos _)] at read
    unfold j at read
    omega
  have broken : x.successor.eval (x.predecessor.eval b) ≠ b := by
    intro restored
    rw [← prev.1,← next.1] at restored
    have recovered := congrArg Kuhn.readSlot restored
    rw [read_bitsAt _ _ next.2,read_bitsAt _ _ jFit] at recovered
    let row : Fin (lineHoles x+1) := ⟨p,(lineHoles_succ x).symm ▸ prev.2⟩
    have chosen := (linePrev_iff x row h).mpr ⟨recovered,rfl⟩
    rw [missing] at chosen
    cases chosen
  have width : b.length = x.successor.inputWidth := bitsAt_width x j
  change EndOfLine.IsSolution x (.vertex b)
  simp [EndOfLine.IsSolution,EndOfLine.check,valid,other,broken,width]

end TFNP.PathCompression
