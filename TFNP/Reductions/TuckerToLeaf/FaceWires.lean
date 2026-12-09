import TFNP.Reductions.TuckerToLeaf.ParityGraph
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram

/-!
# Fixed-width vertex wires for the Tucker parity graph

There are at most `n + 1` points in a simplex of the `n`-dimensional
refined grid. Each fixed-width row contains a presence marker and `n`
coordinate slots. XOR with the encoded start face makes the start the
all-zero vertex used by Leaf.
-/

namespace TFNP.Tucker

open PTime.Encoding
open LinearSystem (magnitudeWidth)

private def faceAxes (x : Instance) : List Unit := x.bounds.map fun _ => ()

private def rowTicks (x : Instance) : List Unit := () :: faceAxes x

private def faceSlotTicks (x : Instance) : List Unit := (rowTicks x).flatMap fun _ => rowTicks x

private def extendFaceWidth (width : List Unit) (bound : Nat) : List Unit :=
  let ticks := magnitudeWidth (2 * bound)
  if width.length < ticks.length then ticks else width

private def faceWidth (x : Instance) : List Unit := x.bounds.foldl extendFaceWidth [()]

def faceWirePorts (x : Instance) : List Unit := (faceSlotTicks x).flatMap fun _ => faceWidth x

private def fixedRow (axes : List Unit) (point : LatticePoint) : LatticePoint :=
  (point ++ axes.map (fun _ => 0)).take axes.length

private def faceValues (axes : List Unit) : List Unit → LatticeFace → List Nat
  | [], _ => []
  | _ :: rows, [] => 0 :: (axes.map (fun _ => 0) ++ faceValues axes rows [])
  | _ :: rows, p :: rest => 1 :: (fixedRow axes p ++ faceValues axes rows rest)

private def readFaceValues (axes : List Unit) : List Unit → List Nat → LatticeFace
  | [], _ => []
  | _ :: rows, values =>
    if values.headD 0 == 1 then
      values.tail.take axes.length :: readFaceValues axes rows (values.tail.drop axes.length)
    else []

private def rawFaceBits (x : Instance) (face : LatticeFace) : Bits :=
  Kuhn.writeSlots (faceWidth x, faceValues (faceAxes x) (rowTicks x) face)

private def unmaskFaceBits (x : Instance) (bits : Bits) : Bits :=
  bits.zipWith (· != ·) (rawFaceBits x (startFace x.bounds))

def encodeFace (input : Instance × LatticeFace) : Bits :=
  unmaskFaceBits input.1 (rawFaceBits input.1 input.2)

def decodeFace (input : Instance × Bits) : LatticeFace :=
  let (x, bits) := input
  readFaceValues (faceAxes x) (rowTicks x) (Kuhn.readSlots (faceWidth x, faceSlotTicks x, unmaskFaceBits x bits))

private theorem fixedRow_length (axes : List Unit) (point : LatticePoint) :
    (fixedRow axes point).length = axes.length := by
  simp only [fixedRow, List.length_take, List.length_append, List.length_map, min_eq_left (Nat.le_add_left _ _)]

private theorem fixedRow_eq (axes : List Unit) (point : LatticePoint) (width : point.length = axes.length) :
    fixedRow axes point = point := by
  unfold fixedRow
  rw [← width, List.take_left]

private theorem faceValues_length (axes rows : List Unit) (face : LatticeFace) :
    (faceValues axes rows face).length = (rows.flatMap fun _ => () :: axes).length := by
  induction rows generalizing face with
  | nil => rfl
  | cons row tail ih =>
    cases face <;> simp [faceValues, ih, fixedRow_length, Nat.add_comm]

private theorem extendFaceWidth_monotone (bounds : List Nat) (start : List Unit) :
    start.length ≤ (bounds.foldl extendFaceWidth start).length := by
  induction bounds generalizing start with
  | nil => rfl
  | cons bound rest ih =>
    rw [List.foldl_cons, extendFaceWidth]
    split
    · rename_i longer
      exact longer.le.trans (ih _)
    · exact ih _

private theorem faceWidth_pos (x : Instance) : 0 < (faceWidth x).length := extendFaceWidth_monotone x.bounds [()]

private theorem faceWidth_fits (x : Instance) (b : Nat) (present : b ∈ x.bounds) :
    2 * b < 2 ^ (faceWidth x).length := by
  have each (bounds : List Nat) (start : List Unit) (present : b ∈ bounds) : (magnitudeWidth (2 * b)).length ≤
      (bounds.foldl extendFaceWidth start).length := by
    induction bounds generalizing start with
    | nil => simp at present
    | cons bound rest ih =>
      rw [List.foldl_cons]
      obtain rfl | tail := List.mem_cons.mp present
      · rw [extendFaceWidth]
        split
        · exact extendFaceWidth_monotone _ _
        · rename_i shorter
          exact (le_of_not_gt shorter).trans (extendFaceWidth_monotone _ _)
      · exact ih _ tail
  exact (LinearSystem.magnitudeWidth_spec _).trans_le (Nat.pow_le_pow_right (by decide) (each x.bounds [()] present))

private theorem faceValues_fit (axes rows : List Unit) (face : LatticeFace) (limit : Nat) (one : 1 < limit)
    (fits : ∀ p ∈ face, ∀ k ∈ p, k < limit) : ∀ k ∈ faceValues axes rows face, k < limit := by
  induction rows generalizing face with
  | nil => simp [faceValues]
  | cons row tail ih =>
    intro k hk
    cases face with
    | nil =>
      simp only [faceValues, List.mem_cons, List.mem_append] at hk
      obtain rfl | zero | later := hk
      · omega
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp zero
        omega
      · exact ih [] fits k later
    | cons p rest =>
      simp only [faceValues, List.mem_cons, List.mem_append] at hk
      obtain rfl | row | later := hk
      · exact one
      · unfold fixedRow at row
        obtain inPoint | filler := List.mem_append.mp (List.mem_of_mem_take row)
        · exact fits p (by simp) k inPoint
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp filler
          omega
      · exact ih rest (fun p hp => fits p (by simp [hp])) k later

private theorem readFaceValues_faceValues (axes rows : List Unit) (face : LatticeFace)
    (room : face.length ≤ rows.length) (width : ∀ p ∈ face, p.length = axes.length) :
    readFaceValues axes rows (faceValues axes rows face) = face := by
  induction rows generalizing face with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp room)
    rfl
  | cons row tail ih =>
    cases face with
    | nil => rfl
    | cons p rest =>
      simp only [faceValues, readFaceValues, List.headD_cons, beq_self_eq_true, ↓reduceIte, List.tail_cons]
      rw [List.take_left' (fixedRow_length axes p), List.drop_left' (fixedRow_length axes p),
        fixedRow_eq axes p (width p (by simp))]
      exact congrArg (p :: ·) (ih rest (by simpa using room) (fun p hp => width p (by simp [hp])))

private theorem rawFaceBits_length (x : Instance) (face : LatticeFace) :
    (rawFaceBits x face).length = (faceWirePorts x).length := by
  rw [rawFaceBits, Kuhn.writeSlots_eq, Kuhn.encodeSlots_length, faceValues_length]
  change (faceSlotTicks x).length * (faceWidth x).length = _
  simp only [faceWirePorts, List.length_flatMap, List.map_const', List.sum_replicate, nsmul_eq_mul]
  norm_cast

theorem encodeFace_length (x : Instance) (face : LatticeFace) :
    (encodeFace (x, face)).length = (faceWirePorts x).length := by
  simp only [encodeFace, unmaskFaceBits, List.length_zipWith, rawFaceBits_length, min_self]

theorem encodeFace_start (x : Instance) : encodeFace (x, startFace x.bounds) = (faceWirePorts x).map (fun _ => false) := by
  have cancel (bits : Bits) : bits.zipWith (· != ·) bits = bits.map (fun _ => false) := by
    induction bits with
    | nil => rfl
    | cons b rest ih => simp only [List.zipWith_cons_cons, bne_self_eq_false, List.map_cons, ih]
  simp only [encodeFace, unmaskFaceBits, cancel, List.map_const', rawFaceBits_length]

private theorem unmask_twice (x : Instance) (face : LatticeFace) :
    unmaskFaceBits x (encodeFace (x, face)) = rawFaceBits x face := by
  have xorTwice (bits mask : Bits) (same : bits.length = mask.length) :
      (bits.zipWith (· != ·) mask).zipWith (· != ·) mask = bits := by
    induction bits generalizing mask with
    | nil => rfl
    | cons b rest ih =>
      cases mask with
      | nil => simp at same
      | cons m suffix =>
        have cancels : ((b != m) != m) = b := by cases b <;> cases m <;> rfl
        simp only [List.zipWith_cons_cons, cancels, ih suffix (by simpa using same)]
  exact xorTwice _ _ (by simp [rawFaceBits_length])

theorem decodeFace_encodeFace (x : Instance) (face : LatticeFace) (valid : faceValid x.bounds face = true)
    (room : face.length ≤ x.bounds.length + 1) : decodeFace (x, encodeFace (x, face)) = face := by
  have one : 1 < 2 ^ (faceWidth x).length := by
    have ticks := faceWidth_pos x
    exact (Nat.one_lt_two_pow' 0).trans_le (Nat.pow_le_pow_right (by decide) ticks)
  have points (p : LatticePoint) (present : p ∈ face) : p.length = (faceAxes x).length := by
    simpa [faceAxes] using (faceValid_point x.bounds face valid p present).length_eq
  have fits : ∀ p ∈ face, ∀ k ∈ p, k < 2 ^ (faceWidth x).length := by
    intro p present k hp
    have within := faceValid_point x.bounds face valid p present
    have mapLeft : (p.zip x.bounds).map Prod.fst = p := List.map_fst_zip within.length_eq.le
    rw [← mapLeft] at hp
    obtain ⟨⟨v, b⟩, inZip, rfl⟩ := List.mem_map.mp hp
    exact (List.forall₂_zip within inZip).trans_lt (faceWidth_fits x b (List.of_mem_zip inZip).2)
  have slots := faceValues_fit (faceAxes x) (rowTicks x) face _ one fits
  simp only [decodeFace, unmask_twice, rawFaceBits, Kuhn.readSlots_eq, Kuhn.writeSlots_eq]
  rw [show (faceSlotTicks x).length = (faceValues (faceAxes x) (rowTicks x) face).length from
    (faceValues_length (faceAxes x) (rowTicks x) face).symm, Kuhn.decodeSlots_encodeSlots _ _ slots]
  exact readFaceValues_faceValues _ _ _ (by simpa [rowTicks, faceAxes] using room) points

end TFNP.Tucker
