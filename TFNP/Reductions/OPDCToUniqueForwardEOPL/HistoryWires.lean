import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierLine

/-! # Fixed-capacity encodings of the OPDC slice histories -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

def roundTicks (x : Instance) : List Unit := () :: GridCoordinates.slotTicks x.bounds

@[simp] theorem roundTicks_length (x : Instance) : (roundTicks x).length = rounds x := by
  simp [roundTicks, GridCoordinates.slotTicks_length, rounds, Instance.slotWidth]

def queryAxes (x : Instance) : List Unit := () :: x.directions.inputs

def queryWidth (x : Instance) : Nat := (queryAxes x).length

def encodeQuery (x : Instance) (p : GridPoint) : Bits := true :: encodePoint x p

def historyAxes (x : Instance) : List Unit := (roundTicks x).flatMap fun _ => queryAxes x

@[simp] theorem historyAxes_length (x : Instance) : (historyAxes x).length = rounds x * queryWidth x := by
  simp [historyAxes, List.length_flatMap, List.map_const', List.sum_replicate, queryWidth]

def encodeHistory (x : Instance) (ps : List GridPoint) : Bits :=
  ps.flatMap (encodeQuery x) ++ ((roundTicks x).drop ps.length).flatMap fun _ => (queryAxes x).map fun _ => false

def decodeHistory (x : Instance) : List Unit → Bits → List GridPoint
  | [], _ => []
  | _ :: ticks, bits =>
    if bits.headD false then
      coordinates x (bits.tail.take x.directions.inputWidth) ::
        decodeHistory x ticks (bits.drop (queryWidth x))
    else []

private theorem query_length {x : Instance} {p : GridPoint} (valid : x.valid = true) (fits : InGrid x p) :
    (encodeQuery x p).length = queryWidth x := by
  simp [encodeQuery, queryWidth, queryAxes, encodePoint_length, fits.length_eq,
    ← pointWidth valid, BooleanCircuit.inputWidth]

private theorem historyPadding_length (x : Instance) (n : Nat) :
    (((roundTicks x).drop n).flatMap fun _ => (queryAxes x).map fun _ => false).length =
      (rounds x - n) * queryWidth x := by
  simp [List.length_flatMap, List.map_const', List.sum_replicate, queryWidth]

theorem encodeHistory_length {x : Instance} {ps : List GridPoint} (valid : x.valid = true)
    (bound : ps.length ≤ rounds x) (fits : ∀ p ∈ ps, InGrid x p) :
    (encodeHistory x ps).length = (historyAxes x).length := by
  have live : (ps.flatMap (encodeQuery x)).length = ps.length * queryWidth x := by
    have querySizes := List.map_congr_left (g := fun _ => queryWidth x) (fun p member => query_length valid (fits p member))
    rw [List.length_flatMap, querySizes]
    simp [List.map_const', List.sum_replicate]
  rw [encodeHistory, List.length_append, live, historyPadding_length, historyAxes_length, ← Nat.add_mul]
  congr 1
  omega

private theorem readQueries {x : Instance} (valid : x.valid = true) {ps : List GridPoint} {ticks : List Unit}
    (bound : ps.length ≤ ticks.length) (fits : ∀ p ∈ ps, InGrid x p) {rest : Bits}
    (padding : rest.headD false = false) : decodeHistory x ticks (ps.flatMap (encodeQuery x) ++ rest) = ps := by
  induction ps generalizing ticks with
  | nil =>
    cases ticks with
    | nil => rfl
    | cons tick ticks =>
      simp only [List.flatMap_nil, List.nil_append, decodeHistory, padding, Bool.false_eq_true, ↓reduceIte]
  | cons p ps ih =>
    cases ticks with
    | nil => simp at bound
    | cons tick ticks =>
      have headFits := fits p List.mem_cons_self
      have length := query_length valid headFits
      have payloadLength : (encodePoint x p).length = x.directions.inputWidth := by
        simpa [encodeQuery, queryWidth, queryAxes, BooleanCircuit.inputWidth] using length
      rw [List.flatMap_cons, List.append_assoc, decodeHistory, List.drop_left' length]
      change coordinates x ((encodePoint x p ++ (ps.flatMap (encodeQuery x) ++ rest)).take
        x.directions.inputWidth) :: decodeHistory x ticks (ps.flatMap (encodeQuery x) ++ rest) = p :: ps
      rw [List.take_left' payloadLength, coordinates_encodePoint headFits,
        ih (by simpa using bound) (fun q member => fits q (List.mem_cons_of_mem _ member))]

theorem decodeHistory_encode {x : Instance} {ps : List GridPoint} (valid : x.valid = true)
    (bound : ps.length < rounds x) (fits : ∀ p ∈ ps, InGrid x p) (tail : Bits) :
    decodeHistory x (roundTicks x) (encodeHistory x ps ++ tail) = ps := by
  rw [encodeHistory, List.append_assoc]
  apply readQueries valid (by simpa using bound.le) fits
  cases h : (roundTicks x).drop ps.length with
  | nil =>
    have l := congrArg List.length h
    simp at l
    omega
  | cons a rest => simp [queryAxes]

end TFNP.OPDC.SliceWalk
