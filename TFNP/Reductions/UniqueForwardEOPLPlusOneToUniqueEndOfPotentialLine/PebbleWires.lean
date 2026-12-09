import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.PebbleLine
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-! # Fixed-width vertices for the pebbling line

A configuration has a time field and one fixed-width slot per pebble. A tag
distinguishes configurations from the all-zero source. Unused pebble slots have
an all-zero payload so they cannot produce duplicate vertices.
-/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL PebbleSchedule
open Kuhn (readSlot writeSlot)

def timeAxes (x : Instance) : List Unit := (() :: pebbleSlots x) ++ (() :: pebbleSlots x)

def vertexAxes (x : Instance) : List Unit :=
  () :: timeAxes x ++ (pebbleSlots x).flatMap fun _ => () :: x.successor.inputs

private def writePebble (x : Instance) : Option Bits → Bits
  | none => false :: x.successor.zero
  | some v => true :: v

private def readPebbles (width : Nat) : List Unit → Bits → Pebbles
  | [], _ => []
  | _ :: slots, rest =>
    (if rest.headD false then some (rest.tail.take width) else none) ::
      readPebbles width slots (rest.drop (width+1))

def zeroWires (x : Instance) : Bits := (vertexAxes x).map fun _ => false

def encodeVertex (x : Instance) : Vertex → Bits
  | .source => zeroWires x
  | .atTime c => true :: (writeSlot (timeAxes x, c.time) ++ c.pebbles.flatMap (writePebble x))

def decodeVertex (x : Instance) (bits : Bits) : Vertex :=
  if bits.headD false then
    .atTime ⟨readSlot (bits.tail.take (timeAxes x).length),
      readPebbles x.successor.inputWidth (pebbleSlots x) (bits.tail.drop (timeAxes x).length)⟩
  else .source

def wireVertex (x : Instance) (bits : Bits) : Bool :=
  bits.length == (vertexAxes x).length && encodeVertex x (decodeVertex x bits) == bits

def Vertex.Fits (x : Instance) : Vertex → Prop
  | .source => True
  | .atTime c => c.time < 2 ^ (timeAxes x).length ∧ c.pebbles.length = depth x ∧
    ∀ v, some v ∈ c.pebbles → v.length = x.successor.inputWidth

private theorem steps_fits (d : Nat) : steps d + 2 ≤ 2 ^ (2 * (d+1)) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have eq : 2 * (d+1+1) = 2 * (d+1) + 2 := by omega
    rw [eq, Nat.pow_add, steps]
    omega

private theorem time_bound (x : Instance) : lastTime x + 1 < 2 ^ (timeAxes x).length := by
  have length : (timeAxes x).length = 2 * (depth x + 1) := by simp [timeAxes]; omega
  rw [length, lastTime_eq]
  have bound := steps_fits (depth x)
  omega

private theorem fits_of_checked {x : Instance} {c : Configuration} (valid : c.check x = true) :
    (Vertex.atTime c).Fits x := by
  obtain ⟨within, well⟩ := Bool.and_eq_true_iff.mp valid
  have within := of_decide_eq_true within
  have relates := (checkPebbles_iff _ _ _).mp well
  have slotCount : (layout x c.time).length = depth x := by simp
  refine ⟨Nat.lt_of_le_of_lt (Nat.le_trans within (Nat.le_succ _)) (time_bound x),
    relates.length_eq.symm.trans slotCount, ?_⟩
  intro u member
  obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp member
  have pair := relates.get (relates.length_eq.symm ▸ hi) hi
  change checkSlot x ((layout x c.time)[i]'(relates.length_eq.symm ▸ hi), c.pebbles[i]) = true at pair
  rw [atI] at pair
  cases opt : (layout x c.time)[i]'(relates.length_eq.symm ▸ hi) with
  | none => simp only [opt, checkSlot, Bool.false_eq_true] at pair
  | some rank => exact ((isVertexAt_iff _ _ _).mp (by simpa only [opt, checkSlot] using pair)).1

private theorem successor_fits (x : Instance) (valid : x.valid = true) {v : Vertex} (fits : v.Fits x) :
    (successor x v).Fits x := by
  cases v with
  | source => exact fits_of_checked (initial_checked x)
  | atTime c =>
    by_cases good : c.check x = true
    · have correct := advance_correct valid good
      cases step : advance x c with
      | ok c' =>
        have h := (step ▸ correct).1
        simpa only [successor, good, ↓reduceIte, step] using fits_of_checked h
      | error a => simpa only [successor, good, ↓reduceIte, step] using fits
    · simpa only [successor, good, Bool.false_eq_true, ↓reduceIte] using fits

private theorem predecessor_fits (x : Instance) (valid : x.valid = true) {v : Vertex} (fits : v.Fits x) :
    (predecessor x v).Fits x := by
  cases v with
  | source => trivial
  | atTime c =>
    by_cases good : c.check x = true
    · by_cases zero : c.time = 0
      · simp [predecessor, good, zero, Vertex.Fits]
      · have correct := rewind_correct valid good (Nat.pos_of_ne_zero zero)
        cases step : rewind x c with
        | ok c' =>
          have h := (step ▸ correct).1
          simpa [predecessor, good, zero, step] using fits_of_checked h
        | error a => simpa only [predecessor, good, beq_iff_eq, zero, ↓reduceIte, step] using fits
    · simpa only [predecessor, good, Bool.false_eq_true, ↓reduceIte] using fits

private theorem writePebble_length (x : Instance) (p : Option Bits)
    (fits : ∀ v, some v = p → v.length = x.successor.inputWidth) :
    (writePebble x p).length = x.successor.inputWidth + 1 := by
  cases p with
  | none => simp [writePebble]
  | some v => simp [writePebble, fits v rfl]

private theorem writePebbles_length (x : Instance) (ps : Pebbles)
    (fits : ∀ v, some v ∈ ps → v.length = x.successor.inputWidth) :
    (ps.flatMap (writePebble x)).length = ps.length * (x.successor.inputWidth + 1) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := writePebble_length x p (fun u eq => fits u (List.mem_cons.mpr (Or.inl eq)))
    have tail := ih fun v h => fits v (List.mem_cons_of_mem _ h)
    simp [List.flatMap_cons, Nat.add_mul, head, tail, Nat.add_comm]

private theorem vertexAxes_length (x : Instance) :
    (vertexAxes x).length = (timeAxes x).length + depth x * (x.successor.inputWidth + 1) + 1 := by
  have number : ((pebbleSlots x).flatMap fun _ => () :: x.successor.inputs).length =
      (pebbleSlots x).length * (x.successor.inputWidth + 1) := by
    generalize pebbleSlots x = axes
    induction axes with
    | nil => simp
    | cons a axes ih => simp [ih, BooleanCircuit.inputWidth, Nat.add_mul, Nat.add_comm]; omega
  simp [vertexAxes, number]

theorem encodeVertex_length (x : Instance) {v : Vertex} (fits : v.Fits x) :
    (encodeVertex x v).length = (vertexAxes x).length := by
  cases v with
  | source => simp [encodeVertex, zeroWires]
  | atTime c =>
    obtain ⟨_, count, width⟩ := fits
    simp [encodeVertex, Kuhn.writeSlot_eq, vertexAxes_length, writePebbles_length x _ width, count]

private theorem readPebbles_write (x : Instance) (slots : List Unit) (ps : Pebbles)
    (count : slots.length = ps.length) (fits : ∀ v, some v ∈ ps → v.length = x.successor.inputWidth) :
    readPebbles x.successor.inputWidth slots (ps.flatMap (writePebble x)) = ps := by
  induction slots generalizing ps with
  | nil => cases ps <;> simp_all [readPebbles]
  | cons _ slots ih =>
    cases ps with
    | nil => simp at count
    | cons p ps =>
      have remaining := ih ps (by simpa using count) (fun v h => fits v (List.mem_cons_of_mem _ h))
      have headWidth := writePebble_length x p (fun u eq => fits u (List.mem_cons.mpr (Or.inl eq)))
      have drop : ((writePebble x p) ++ ps.flatMap (writePebble x)).drop (x.successor.inputWidth+1) =
          ps.flatMap (writePebble x) := List.drop_left' headWidth
      cases p with
      | none =>
        rw [List.flatMap_cons, readPebbles, drop, remaining]
        rfl
      | some v =>
        have width := fits v (by simp)
        rw [List.flatMap_cons, readPebbles, drop, remaining]
        change some ((v ++ ps.flatMap (writePebble x)).take x.successor.inputWidth) :: ps = some v :: ps
        rw [List.take_left' width]

theorem decode_encode (x : Instance) {v : Vertex} (fits : v.Fits x) : decodeVertex x (encodeVertex x v) = v := by
  cases v with
  | source => simp [encodeVertex, decodeVertex, zeroWires, vertexAxes]
  | atTime c =>
    obtain ⟨time, size, widths⟩ := fits
    have decodePebbles := readPebbles_write x (pebbleSlots x) c.pebbles (by simp [size]) widths
    have h := Kuhn.encodeSlot_length (timeAxes x).length c.time
    simp only [encodeVertex, decodeVertex, List.headD_cons, ↓reduceIte, List.tail_cons, Kuhn.writeSlot_eq]
    rw [List.take_left' h, List.drop_left' h, Kuhn.readSlot_eq, Kuhn.decodeSlot_encodeSlot _ _ time, decodePebbles]

private theorem readPebbles_fits (width : Nat) (slots : List Unit) (bits : Bits)
    (size : slots.length * (width + 1) ≤ bits.length) :
    (readPebbles width slots bits).length = slots.length ∧
      ∀ v, some v ∈ readPebbles width slots bits → v.length = width := by
  induction slots generalizing bits with
  | nil => simp [readPebbles]
  | cons _ slots ih =>
    have rest : slots.length * (width+1) ≤ (bits.drop (width+1)).length := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at size
      rw [List.length_drop]
      omega
    obtain ⟨count, fitted⟩ := ih _ rest
    refine ⟨by simp [readPebbles, count], ?_⟩
    intro v member
    rcases List.mem_cons.mp member with same | inner
    · split at same
      · obtain rfl := Option.some.inj same
        rw [List.length_take, List.length_tail]
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at size
        omega
      · contradiction
    · exact fitted v inner

private theorem readSlot_lt_pow (bits : Bits) : readSlot bits < 2 ^ bits.length := by
  rw [Kuhn.readSlot_eq]
  induction bits with
  | nil => decide
  | cons bit bits ih => cases bit <;> simp [Kuhn.decodeSlot, Nat.pow_succ] <;> omega

theorem decode_fits (x : Instance) {bits : Bits} (width : bits.length = (vertexAxes x).length) :
    (decodeVertex x bits).Fits x := by
  rw [vertexAxes_length] at width
  unfold decodeVertex
  split
  · have counts : depth x * (x.successor.inputWidth + 1) ≤
        (bits.tail.drop (timeAxes x).length).length := by rw [List.length_drop, List.length_tail, width]; omega
    obtain ⟨count, fits⟩ := readPebbles_fits x.successor.inputWidth (pebbleSlots x)
      (bits.tail.drop (timeAxes x).length) (by simpa only [pebbleSlots_length] using counts)
    have time := readSlot_lt_pow (bits.tail.take (timeAxes x).length)
    have full : (bits.tail.take (timeAxes x).length).length = (timeAxes x).length := by
      rw [List.length_take, List.length_tail, width]
      omega
    rw [full] at time
    exact ⟨time, count.trans (pebbleSlots_length x), fits⟩
  · trivial

theorem wireVertex_encode (x : Instance) {v : Vertex} (fits : v.Fits x) : wireVertex x (encodeVertex x v) = true := by
  simp [wireVertex, encodeVertex_length x fits, decode_encode x fits]

def wireStep (input : Instance × Bool × Bits) : Bits :=
  let (x, backwards, bits) := input
  if x.valid && wireVertex x bits then
    let v := decodeVertex x bits
    let out := encodeVertex x (if backwards then predecessor x v else successor x v)
    if out.length == (vertexAxes x).length then out else bits
  else bits

theorem wireStep_length (x : Instance) (backwards : Bool) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (wireStep (x, backwards, bits)).length = (vertexAxes x).length := by
  simp only [wireStep]; split
  · let output := encodeVertex x (if backwards then predecessor x (decodeVertex x bits) else successor x (decodeVertex x bits))
    change (if output.length == (vertexAxes x).length then output else bits).length = (vertexAxes x).length
    by_cases well : output.length = (vertexAxes x).length <;> simp [well, width]
  · exact width

theorem wireStep_encode (x : Instance) (valid : x.valid = true) (backwards : Bool) {v : Vertex} (fits : v.Fits x) :
    wireStep (x, backwards, encodeVertex x v) = encodeVertex x (if backwards then predecessor x v else successor x v) := by
  have output : (if backwards then predecessor x v else successor x v).Fits x := by
    cases backwards
    · exact successor_fits x valid fits
    · exact predecessor_fits x valid fits
  simp [wireStep, valid, wireVertex_encode x fits, decode_encode x fits, encodeVertex_length x output]

theorem wireStep_canonical (x : Instance) (valid : x.valid = true) (backwards : Bool) {bits : Bits}
    (canonical : wireVertex x bits = true) :
    wireStep (x, backwards, bits) =
      encodeVertex x (if backwards then predecessor x (decodeVertex x bits) else successor x (decodeVertex x bits)) := by
  obtain ⟨width, encode⟩ := Bool.and_eq_true_iff.mp canonical
  have fits := decode_fits x (beq_iff_eq.mp width)
  simpa only [beq_iff_eq.mp encode] using wireStep_encode x valid backwards fits

theorem wireStep_notCanonical (x : Instance) (backwards : Bool) {bits : Bits}
    (bad : ¬wireVertex x bits = true) : wireStep (x, backwards, bits) = bits := by
  simp [wireStep, Bool.eq_false_iff.mpr bad]

theorem wireVertex_step (x : Instance) (valid : x.valid = true) (backwards : Bool) {bits : Bits}
    (canonical : wireVertex x bits = true) : wireVertex x (wireStep (x, backwards, bits)) = true := by
  rw [wireStep_canonical x valid backwards canonical]
  obtain ⟨width, _⟩ := Bool.and_eq_true_iff.mp canonical
  have fits := decode_fits x (beq_iff_eq.mp width)
  cases backwards
  · exact wireVertex_encode x (successor_fits x valid fits)
  · exact wireVertex_encode x (predecessor_fits x valid fits)

theorem decode_wireStep (x : Instance) (valid : x.valid = true) (backwards : Bool) {bits : Bits}
    (canonical : wireVertex x bits = true) :
    decodeVertex x (wireStep (x, backwards, bits)) =
      (if backwards then predecessor x (decodeVertex x bits) else successor x (decodeVertex x bits)) := by
  have h := (Bool.and_eq_true_iff.mp canonical).1
  have fits := decode_fits x (beq_iff_eq.mp h)
  rw [wireStep_canonical x valid backwards canonical]
  cases backwards
  · exact decode_encode x (successor_fits x valid fits)
  · exact decode_encode x (predecessor_fits x valid fits)

def wireRank (input : Instance × Bits) : Bits :=
  let (x, bits) := input
  (writeSlot (timeAxes x, (decodeVertex x bits).potential)).reverse

theorem wireRank_length (x : Instance) (bits : Bits) :
    (wireRank (x, bits)).length = (timeAxes x).length := by
  simp [wireRank, Kuhn.writeSlot_eq]

private theorem unsigned_reverse (bits : Bits) : LocalOpt.unsigned bits.reverse = readSlot bits := by
  unfold LocalOpt.unsigned readSlot
  apply congrArg (fun f : Nat → Bool → Nat => bits.reverse.foldl f 0)
  funext n b
  exact Nat.add_comm _ _

theorem wireRank_value (x : Instance) {bits : Bits}
    (checked : ∀ c, decodeVertex x bits = .atTime c → c.check x = true) :
    LocalOpt.unsigned (wireRank (x, bits)) = (decodeVertex x bits).potential := by
  simp only [wireRank, unsigned_reverse, Kuhn.readSlot_eq, Kuhn.writeSlot_eq]
  apply Kuhn.decodeSlot_encodeSlot
  cases h : decodeVertex x bits with
  | source => exact Nat.two_pow_pos _
  | atTime c =>
    have within := of_decide_eq_true ((Bool.and_eq_true_iff.mp (checked c h)).1)
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right within 1) (time_bound x)

theorem active_checked (x : Instance) (valid : x.valid = true) {bits : Bits}
    (active : wireStep (x, false, bits) ≠ bits) :
    wireVertex x bits = true ∧ ∀ c, decodeVertex x bits = .atTime c → c.check x = true := by
  have canonical : wireVertex x bits = true := by
    by_contra h
    exact active (wireStep_notCanonical x false h)
  refine ⟨canonical, ?_⟩
  intro c decoded
  by_contra bad
  have advances := wireStep_canonical x valid false canonical
  have encode := beq_iff_eq.mp ((Bool.and_eq_true_iff.mp canonical).2)
  rw [decoded] at advances encode
  simp only [Bool.false_eq_true, ↓reduceIte, successor, bad] at advances
  exact active (advances.trans encode)

end TFNP.ForwardLinePebbling
