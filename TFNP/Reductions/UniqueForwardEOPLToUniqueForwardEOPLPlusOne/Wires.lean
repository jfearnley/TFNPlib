import TFNP.Reductions.UniqueForwardEOPLToUniqueForwardEOPLPlusOne.Meter
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-!
# Fixed-width slots for a metered forward line

The leading tag marks stopped states. The old vertex and the clock use
fixed-width fields. The complete zero assignment encodes the initial
vertex at time zero.
-/

namespace TFNP.UniqueForwardEOPL

open PTime.Encoding
open Kuhn (writeSlot readSlot encodeSlot decodeSlot)

def clockAxes (x : Instance) : List Unit := x.potential.outputs.map fun _ => ()

def meterAxes (x : Instance) : List Unit := () :: x.successor.inputs ++ clockAxes x

def wirePosition (x : Instance) (w : Bits) : MeteredPosition :=
  ⟨w.tail.take x.successor.inputWidth, readSlot (w.tail.drop x.successor.inputWidth)⟩

def positionWires (x : Instance) (p : MeteredPosition) : Bits :=
  false :: (p.vertex ++ writeSlot (clockAxes x, p.time))

def isMeteredVertex (x : Instance) (w : Bits) : Bool :=
  w.length == (meterAxes x).length && !(w.headD true) && (wirePosition x w).check x

def meterStep (input : Instance × Bits) : Bits :=
  let (x, w) := input
  if x.valid && isMeteredVertex x w then
    match advance (x, wirePosition x w) with
    | none => true :: w.tail
    | some p => positionWires x p
  else w

def meterRank (input : Instance × Bits) : Bits :=
  (input.2.tail.drop input.1.successor.inputWidth).reverse

theorem wirePosition_rank (x : Instance) (w : Bits) :
    LocalOpt.unsigned (meterRank (x, w)) = (wirePosition x w).time := by
  let bits := w.tail.drop x.successor.inputWidth
  change bits.reverse.foldl LocalOpt.unsignedStep 0 = readSlot bits
  unfold readSlot
  apply congrArg (fun f : Nat → Bool → Nat => bits.reverse.foldl f 0)
  funext n b
  exact Nat.add_comm _ _

private theorem slot_roundtrip (bits : Bits) : encodeSlot bits.length (decodeSlot bits) = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    have modd : 2 * decodeSlot bits % 2 = 0 := by omega
    have divd : (1 + 2 * decodeSlot bits) / 2 = decodeSlot bits := by omega
    have modone : (1 + 2 * decodeSlot bits) % 2 = 1 := by omega
    cases b <;> simp [encodeSlot, decodeSlot, modd, divd, modone, ih]

theorem positionWires_length (x : Instance) (p : MeteredPosition) (width : p.vertex.length = x.successor.inputWidth) :
    (positionWires x p).length = (meterAxes x).length := by
  simp [positionWires, meterAxes, Kuhn.writeSlot_eq, width, BooleanCircuit.inputWidth]

theorem wirePosition_positionWires (x : Instance) (p : MeteredPosition)
    (width : p.vertex.length = x.successor.inputWidth) (fits : p.time < 2 ^ (clockAxes x).length) :
    wirePosition x (positionWires x p) = p := by
  simp [wirePosition, positionWires, ← width, Kuhn.readSlot_eq, Kuhn.writeSlot_eq,
    Kuhn.decodeSlot_encodeSlot _ _ fits]

theorem positionWires_wirePosition (x : Instance) (w : Bits)
    (active : isMeteredVertex x w = true) : positionWires x (wirePosition x w) = w := by
  simp only [isMeteredVertex, Bool.and_eq_true, beq_iff_eq] at active
  cases w with
  | nil => simp at active
  | cons tag rest =>
    have isFalse : tag = false := by simpa using active.1.2
    subst tag
    have width : (rest.drop x.successor.inputWidth).length = (clockAxes x).length := by
      have length := active.1.1
      simp [meterAxes, BooleanCircuit.inputWidth] at length ⊢
      omega
    simp only [wirePosition, positionWires, List.tail_cons, Kuhn.writeSlot_eq, Kuhn.readSlot_eq, ← width,
      slot_roundtrip, List.take_append_drop]

theorem potential_fits (x : Instance) (v : Bits) : x.value v < 2 ^ (clockAxes x).length := by
  have h := LocalOpt.unsigned_lt_pow (x.potential.eval v)
  rw [x.potential.eval_length] at h
  simpa only [Instance.value, clockAxes, List.length_map, BooleanCircuit.outputWidth] using h

theorem meterStep_length (x : Instance) (w : Bits)
    (width : w.length = (meterAxes x).length) : (meterStep (x, w)).length = w.length := by
  unfold meterStep
  dsimp only
  split
  · rename_i active
    obtain ⟨valid, metered⟩ := Bool.and_eq_true_iff.mp active
    have positionOK := (Bool.and_eq_true_iff.mp metered).2
    cases step : advance (x, wirePosition x w) with
    | none => cases w <;> simp [meterAxes] at width ⊢
    | some p =>
      have pOK := (advance_correct valid positionOK step).1
      exact (positionWires_length x p ((p.check_iff x).mp pOK).1).trans width.symm
  · rfl

theorem meterRank_length (x : Instance) (w : Bits) (width : w.length = (meterAxes x).length) :
    (meterRank (x, w)).length = (clockAxes x).length := by
  cases w with
  | nil => simp [meterAxes] at width
  | cons b w =>
    simp [meterAxes] at width
    simp [meterRank, BooleanCircuit.inputWidth, width]

theorem meterStep_active {x : Instance} (valid : x.valid = true) {w : Bits}
    (active : isMeteredVertex x w = true) : meterStep (x, w) ≠ w := by
  have positionOK := (Bool.and_eq_true_iff.mp active).2
  simp only [meterStep, valid, active, Bool.and_self, ↓reduceIte]
  cases step : advance (x, wirePosition x w) with
  | none =>
    intro eq
    have head : true = w.headD true := congrArg (fun b : Bits => b.headD true) eq
    have initial := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp active).1).2
    have notToFalse (b : Bool) (h : (!b) = true) : b = false := by
      cases b with
      | false => rfl
      | true => cases h
    have headFalse := notToFalse _ initial
    exact Bool.noConfusion (head.trans headFalse)
  | some p =>
    obtain ⟨pOK, time⟩ := advance_correct valid positionOK step
    have fits := (advance_clock_le step).trans_lt (potential_fits x _)
    have position := wirePosition_positionWires x p ((p.check_iff x).mp pOK).1 fits
    intro eq
    change positionWires x p = w at eq
    rw [eq] at position
    exact Nat.ne_of_lt (Nat.lt_succ_self (wirePosition x w).time)
      ((congrArg MeteredPosition.time position).trans time)

theorem isMeteredVertex_of_step {x : Instance} {w : Bits} (moved : meterStep (x, w) ≠ w) :
    isMeteredVertex x w = true := by
  cases h : isMeteredVertex x w with
  | false => exact False.elim (moved (by simp [meterStep, h]))
  | true => rfl

theorem successor_isMeteredVertex {x : Instance} (valid : x.valid = true) {w : Bits}
    (active : isMeteredVertex x w = true) {p : MeteredPosition} (step : advance (x, wirePosition x w) = some p) :
    isMeteredVertex x (meterStep (x, w)) = true ∧
      (wirePosition x (meterStep (x, w))).time = (wirePosition x w).time + 1 := by
  have positionOK := (Bool.and_eq_true_iff.mp active).2
  obtain ⟨pOK, time⟩ := advance_correct valid positionOK step
  have width := ((p.check_iff x).mp pOK).1
  have fits := (advance_clock_le step).trans_lt (potential_fits x _)
  have wireStep : meterStep (x, w) = positionWires x p := by simp [meterStep, valid, active, step]
  rw [wireStep, wirePosition_positionWires x p width fits]
  refine ⟨?_, time⟩
  simp only [isMeteredVertex, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨positionWires_length x p width, rfl⟩,
    (wirePosition_positionWires x p width fits).symm ▸ pOK⟩

theorem meterSource (x : Instance) (valid : x.valid = true) :
    let zero : Bits := (meterAxes x).map fun _ => false
    meterStep (x, zero) ≠ zero ∧ LocalOpt.unsigned (meterRank (x, zero)) = 0 := by
  let source : MeteredPosition := ⟨x.successor.zero, 0⟩
  have eq : positionWires x source = (meterAxes x).map (fun _ => false) := by
    simp [positionWires, source, meterAxes, BooleanCircuit.zero, clockAxes, Kuhn.writeSlot_eq]
  have width := x.successor.zero_length
  have decoded := wirePosition_positionWires x source width (by exact Nat.two_pow_pos _)
  have pOK : source.check x = true := by
    simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at valid
    exact (source.check_iff x).mpr ⟨width, valid.1.2.symm, valid.2.le, Or.inl valid.2.symm⟩
  have active : isMeteredVertex x (positionWires x source) = true := by
    have w := positionWires_length x source width
    simp only [isMeteredVertex, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨w, rfl⟩, decoded.symm ▸ pOK⟩
  change meterStep (x, _) ≠ _ ∧ LocalOpt.unsigned (meterRank (x, _)) = 0
  rw [← eq, wirePosition_rank, decoded]
  exact ⟨meterStep_active valid active, rfl⟩

end TFNP.UniqueForwardEOPL
