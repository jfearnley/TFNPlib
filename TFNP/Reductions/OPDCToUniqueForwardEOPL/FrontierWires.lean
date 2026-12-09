import TFNP.Reductions.OPDCToUniqueForwardEOPL.HistoryWires

/-! # Fixed-width vertices for the scheduled OPDC line -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

def frontierAxes (x : Instance) : List Unit := x.bounds.flatMap fun _ => historyAxes x

def vertexAxes (x : Instance) : List Unit := () :: () :: frontierAxes x

def encodeFrontier (x : Instance) (f : Frontier) : Bits := f.flatMap (encodeHistory x)

def decodeFrontier (x : Instance) : List Nat → Bits → Frontier
  | [], _ => []
  | _ :: rest, bits =>
    let width := (historyAxes x).length
    decodeHistory x (roundTicks x) (bits.take width) :: decodeFrontier x rest (bits.drop width)

def encodeVertex (x : Instance) : Vertex → Bits
  | .source => false :: false :: (frontierAxes x).map (fun _ => false)
  | .sink => false :: true :: (frontierAxes x).map (fun _ => false)
  | .atFrontier f => true :: false :: encodeFrontier x f

def decodeVertex (x : Instance) (bits : Bits) : Vertex :=
  if bits.headD false then .atFrontier (decodeFrontier x x.bounds (bits.drop 2))
  else if bits.tail.headD false then .sink else .source

def wireVertex (x : Instance) (bits : Bits) : Bool :=
  bits.length == (vertexAxes x).length && encodeVertex x (decodeVertex x bits) == bits

def FitsHistory (x : Instance) (log : List GridPoint) : Prop :=
  log.length < rounds x ∧ ∀ p ∈ log, InGrid x p

def Vertex.Fits (x : Instance) : Vertex → Prop
  | .source | .sink => True
  | .atFrontier f => f.length = x.bounds.length ∧ ∀ log ∈ f, FitsHistory x log

private theorem frontierPoint_histories {x : Instance} {remaining : Nat} {suffix : List Nat}
    {f : Frontier} {p : GridPoint} (point : frontierPoint x remaining suffix f = some p) :
    ∀ log ∈ f, FitsHistory x log := by
  induction f generalizing remaining suffix with
  | nil => simp
  | cons first inside ih =>
    cases remaining with
    | zero => contradiction
    | succ i =>
      obtain ⟨s, read, out⟩ := Option.bind_eq_some_iff.mp point
      intro log member
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨state, history, _⟩ := readFrame_replays read
        have initial : SliceProgress.Checked x (i+1-1) suffix (.search Bracket.initial) :=
          Bracket.initial_checked x (i+1-1) suffix
        exact ⟨readFrame_round read, replay_log_inGrid initial history⟩
      · exact ih out log later

theorem fits_of_topPoint {x : Instance} {f : Frontier} {p : GridPoint} (well : topPoint x f = some p) :
    (Vertex.atFrontier f).Fits x := ⟨(frontierPoint_digits well).1, frontierPoint_histories well⟩

theorem fits_of_active {x : Instance} {v : Vertex} (active : successor x v ≠ v) : v.Fits x := by
  cases v with
  | source | sink => trivial
  | atFrontier f =>
    cases h : topPoint x f with
    | none => exact (active (by simp [successor_atFrontier, h])).elim
    | some p => exact fits_of_topPoint h

theorem fits_successor {x : Instance} (valid : x.valid = true) {v : Vertex} (fits : v.Fits x) :
    (successor x v).Fits x := by
  cases v with
  | source =>
    obtain ⟨p, ready⟩ := Option.isSome_iff_exists.mp (topPoint_initial valid)
    exact fits_of_topPoint ready
  | sink => trivial
  | atFrontier f =>
    cases well : topPoint x f with
    | none => simpa only [successor_atFrontier, well] using fits
    | some p =>
      have law := advance_correct valid le_rfl (FitsSuffix.top x) well
      simp only [successor_atFrontier, well, topAdvance_eq_of_point well]
      cases step : advance x x.bounds.length [] f with
      | error a => trivial
      | ok result =>
        rw [step] at law
        cases result with
        | done q => trivial
        | more next =>
          obtain ⟨q, ready⟩ := Option.isSome_iff_exists.mp law.1
          exact fits_of_topPoint ready

private theorem frontierAxes_length (x : Instance) : (frontierAxes x).length =
    x.bounds.length * (historyAxes x).length := by
  simp [frontierAxes, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem encodeFrontier_length {x : Instance} (valid : x.valid = true) (f : Frontier)
    (well : ∀ log ∈ f, FitsHistory x log) : (encodeFrontier x f).length = f.length * (historyAxes x).length := by
  rw [encodeFrontier, List.length_flatMap]
  have historySizes := List.map_congr_left (g := fun _ => (historyAxes x).length)
    (fun log member => encodeHistory_length valid (well log member).1.le (well log member).2)
  rw [historySizes]
  simp [List.map_const', List.sum_replicate]

theorem encodeVertex_length {x : Instance} {v : Vertex} (valid : x.valid = true) (fits : v.Fits x) :
    (encodeVertex x v).length = (vertexAxes x).length := by
  cases v with
  | source => simp [encodeVertex, vertexAxes]
  | sink => simp [encodeVertex, vertexAxes]
  | atFrontier f =>
    obtain ⟨len, logs⟩ := fits
    simp [encodeVertex, vertexAxes, encodeFrontier_length valid f logs, len, frontierAxes_length]

private theorem decodeFrontier_encode {x : Instance} (valid : x.valid = true) {shape : List Nat} {f : Frontier}
    (len : shape.length = f.length) (well : ∀ log ∈ f, FitsHistory x log) :
    decodeFrontier x shape (encodeFrontier x f) = f := by
  induction shape generalizing f with
  | nil => cases f <;> simp_all [decodeFrontier]
  | cons _ axes ih =>
    cases f with
    | nil => simp at len
    | cons log inside =>
      have fits := well log List.mem_cons_self
      have field := encodeHistory_length valid fits.1.le fits.2
      have head := decodeHistory_encode valid fits.1 fits.2 []
      simp only [List.append_nil] at head
      have more := ih (Nat.succ.inj len) (fun log member => well log (List.mem_cons_of_mem _ member))
      change decodeFrontier x (_ :: axes) (encodeHistory x log ++ encodeFrontier x inside) = _
      simp only [decodeFrontier, List.take_left' field, List.drop_left' field, head, more]

theorem decodeVertex_encode {x : Instance} {v : Vertex} (valid : x.valid = true) (fits : v.Fits x) :
    decodeVertex x (encodeVertex x v) = v := by
  cases v with
  | source => rfl
  | sink => rfl
  | atFrontier f =>
    obtain ⟨len, logs⟩ := fits
    simp [encodeVertex, decodeVertex, decodeFrontier_encode valid len.symm logs]

theorem wireVertex_encode {x : Instance} {v : Vertex} (valid : x.valid = true) (fits : v.Fits x) :
    wireVertex x (encodeVertex x v) = true := by
  simp [wireVertex, encodeVertex_length valid fits, decodeVertex_encode valid fits]

end TFNP.OPDC.SliceWalk
