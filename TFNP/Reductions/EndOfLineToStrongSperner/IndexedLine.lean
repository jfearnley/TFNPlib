import TFNP.Reductions.EndOfLineToStrongSperner.ActivePlanarRoute
import TFNP.Reductions.EndOfLineToStrongSperner.LineEndpoints

/-! # Index fixed-width line vertices by their Boolean values -/

namespace TFNP.PlanarPath

open Kuhn LinearFixpoint
open EndOfLineToLeaf (active incoming inverseAt)

private theorem decode_bound (bits : Bits) : decodeSlot bits < 2^bits.length := by
  induction bits with
  | nil => decide
  | cons b tail ih =>
    rw [decodeSlot,List.length_cons,Nat.pow_succ]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega

private theorem encode_decode (bits : Bits) : encodeSlot bits.length (decodeSlot bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    rw [List.length_cons,decodeSlot,encodeSlot]
    cases b
    · have half : (0+2*decodeSlot tail)/2 = decodeSlot tail := by omega
      have mod : (0+2*decodeSlot tail)%2 = 0 := by omega
      simp only [Bool.false_eq_true,↓reduceIte,half,mod,Nat.reduceBEq,ih]
    · have half : (1+2*decodeSlot tail)/2 = decodeSlot tail := by omega
      have mod : (1+2*decodeSlot tail)%2 = 1 := by omega
      simp only [↓reduceIte,half,mod,Nat.reduceBEq,ih]

theorem bitsAt_width (x : EndOfLine.Instance) (v : Nat) :
    (bitsAt x v).length = x.successor.inputWidth := by
  rw [bitsAt,writeSlot_eq,encodeSlot_length]
  rfl

theorem vertexCount_eq (x : EndOfLine.Instance) : vertexCount x = 2^x.successor.inputWidth := by
  rw [vertexCount,powerFor_eq]
  rfl

theorem bitsAt_zero (x : EndOfLine.Instance) : bitsAt x 0 = x.zero := by
  rw [bitsAt,writeSlot_eq,encodeSlot_zero,EndOfLine.Instance.zero,BooleanCircuit.zero,List.map_const']

theorem read_bitsAt (x : EndOfLine.Instance) (v : Nat) (inside : v < vertexCount x) :
    readSlot (bitsAt x v) = v := by
  rw [readSlot_eq,bitsAt,writeSlot_eq,decodeSlot_encodeSlot]
  exact vertexCount_eq x ▸ inside

theorem bitsAt_read (x : EndOfLine.Instance) (v : Bits) (width : v.length = x.successor.inputWidth) :
    bitsAt x (readSlot v) = v := by
  rw [bitsAt,readSlot_eq,writeSlot_eq]
  change encodeSlot x.successor.inputWidth (decodeSlot v) = v
  rw [← width]
  exact encode_decode v

theorem readSlot_bound (x : EndOfLine.Instance) (v : Bits) (width : v.length = x.successor.inputWidth) :
    readSlot v < vertexCount x := by
  rw [readSlot_eq,vertexCount_eq,← width]
  exact decode_bound v

private theorem lineWidth (x : EndOfLine.Instance) (valid : x.valid = true) (w : Bits) :
    (x.successor.eval w).length = x.successor.inputWidth ∧
      (x.predecessor.eval w).length = x.successor.inputWidth := by
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq] at valid
  rw [x.successor.eval_length,x.predecessor.eval_length]
  exact ⟨valid.1.1.1.1.2.symm,valid.1.1.1.2.2.symm.trans valid.1.1.2.symm⟩

theorem indexedSuccessor (x : EndOfLine.Instance) (valid : x.valid = true) (i : Nat) :
    bitsAt x (vertexNext x i) = x.successor.eval (bitsAt x i) ∧ vertexNext x i < vertexCount x := by
  have width := (lineWidth x valid (bitsAt x i)).1
  exact ⟨bitsAt_read x _ width,readSlot_bound x _ width⟩

theorem indexedPredecessor (x : EndOfLine.Instance) (valid : x.valid = true) (i : Nat) :
    bitsAt x (vertexPrev x i) = x.predecessor.eval (bitsAt x i) ∧ vertexPrev x i < vertexCount x := by
  have width := (lineWidth x valid (bitsAt x i)).2
  exact ⟨bitsAt_read x _ width,readSlot_bound x _ width⟩

theorem activeArc_outgoing (x : EndOfLine.Instance) (valid : x.valid = true) (v : Nat)
    (inside : v < vertexCount x) : activeArc x v (vertexNext x v) = active x (bitsAt x v) := by
  have opposed := indexedSuccessor x valid v
  have arrives := indexedPredecessor x valid (vertexNext x v)
  have diff : (v == vertexNext x v) = (x.successor.eval (bitsAt x v) == bitsAt x v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← opposed.1]
    constructor
    · exact fun h => congrArg (bitsAt x) h.symm
    · intro h
      have eq := congrArg readSlot h
      rw [read_bitsAt _ _ opposed.2,read_bitsAt _ _ inside] at eq
      exact eq.symm
  have inv : (vertexPrev x (vertexNext x v) == v) = inverseAt x (bitsAt x v) := by
    unfold inverseAt
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← opposed.1,← arrives.1]
    constructor
    · exact fun h => congrArg (bitsAt x) h
    · intro h
      have eq := congrArg readSlot h
      rwa [read_bitsAt _ _ arrives.2,read_bitsAt _ _ inside] at eq
  simp [activeArc,active,inside,opposed.2,diff,inv]

theorem activeArc_incoming (x : EndOfLine.Instance) (valid : x.valid = true) (v : Nat)
    (inside : v < vertexCount x) : activeArc x (vertexPrev x v) v = incoming x (bitsAt x v) := by
  have opposed := indexedPredecessor x valid v
  have leaves := indexedSuccessor x valid (vertexPrev x v)
  have diff : (vertexPrev x v == v) = (x.predecessor.eval (bitsAt x v) == bitsAt x v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← opposed.1]
    constructor
    · exact fun h => congrArg (bitsAt x) h
    · intro h
      have eq := congrArg readSlot h
      rwa [read_bitsAt _ _ opposed.2,read_bitsAt _ _ inside] at eq
  have inv : (vertexNext x (vertexPrev x v) == v) =
      (x.successor.eval (x.predecessor.eval (bitsAt x v)) == bitsAt x v) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,← opposed.1,← leaves.1]
    constructor
    · exact fun h => congrArg (bitsAt x) h
    · intro h
      have eq := congrArg readSlot h
      rwa [read_bitsAt _ _ leaves.2,read_bitsAt _ _ inside] at eq
  simp [activeArc,incoming,inside,opposed.2,diff,inv]

theorem indexedEndpoint (x : EndOfLine.Instance) (valid : x.valid = true) (v : Nat)
    (inside : v < vertexCount x) (other : v ≠ 0)
    (degree : activeArc x v (vertexNext x v) ≠ activeArc x (vertexPrev x v) v) :
    EndOfLine.IsSolution x (.vertex (bitsAt x v)) := by
  have different : bitsAt x v ≠ x.zero := by
    intro equal
    have eq := congrArg readSlot equal
    have zeroInside : 0 < vertexCount x := vertexCount_eq x ▸ Nat.two_pow_pos _
    rw [← bitsAt_zero x,read_bitsAt _ _ inside,read_bitsAt _ _ zeroInside] at eq
    exact other eq
  rw [activeArc_outgoing x valid v inside,activeArc_incoming x valid v inside] at degree
  exact EndOfLine.solution_of_retained_endpoint x _ valid (bitsAt_width x v) different degree

end TFNP.PlanarPath
