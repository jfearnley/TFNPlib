import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.UniqueForwardEOPLToUniqueForwardEOPLPlusOne.Wires

/-! # UniqueForwardEOPL reduces to its unit-increment variant -/

namespace TFNP.UniqueForwardEOPL

open PTime PTime.Encoding PTime.TM ProgramCircuit

abbrev ModeInput := Instance × Bool

def meterProgram (input : ModeInput × Bits) : Bits :=
  if input.1.2 then meterRank (input.1.1, input.2) else meterStep (input.1.1, input.2)

def meterInputs (input : ModeInput) : List Unit := meterAxes input.1

def meterOutputs (input : ModeInput) : List Unit :=
  if input.2 then clockAxes input.1 else meterAxes input.1

private theorem program_length (mode : ModeInput) (w : Bits) (width : w.length = (meterInputs mode).length) :
    (meterProgram (mode, w)).length = (meterOutputs mode).length := by
  rcases mode with ⟨x, mode⟩
  cases mode
  · exact (meterStep_length x w width).trans width
  · exact meterRank_length x w width

ptime_encoding meterModeEncoding : ModeInput
ptime_encoding meterProgramEncoding : ModeInput × Bits
ptime_compile meterProgram
ptime_compile meterInputs
ptime_compile meterOutputs

private noncomputable def rawMeterCertificate :
    @Certificate (ModeInput × Bits) (fun _ => Bits) meterProgramEncoding
      (fun _ => Raw.encoding) meterProgram :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp meterProgram_tm_certificate

private def meterPorts (mode : ModeInput) : Ports :=
  pairPorts (meterModeEncoding.encode mode, meterInputs mode, meterOutputs mode)

private noncomputable def meterCircuit (mode : ModeInput) : BooleanCircuit :=
  specialize rawMeterCertificate (meterPorts mode)

private theorem meterCircuit_correct (mode : ModeInput) (w : Bits) (width : w.length = (meterInputs mode).length) :
    (meterCircuit mode).valid = true ∧ (meterCircuit mode).inputWidth = (meterInputs mode).length ∧
      (meterCircuit mode).outputWidth = (meterOutputs mode).length ∧
      (meterCircuit mode).eval w = meterProgram (mode, w) := by
  have stream : meterProgramEncoding.encode (mode, w) = (meterPorts mode).header ++ encodeList encodeBool w := by
    change constructor 0 (meterModeEncoding.encode mode ++ (vertexEncoding.encode w ++ [])) = _
    simp only [meterPorts, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct rawMeterCertificate (meterPorts mode) mode w width
    (program_length mode w width) stream

private def attachCircuits (input : BooleanCircuit × BooleanCircuit) : Instance := ⟨input.1, input.2⟩
private def stepMode (x : Instance) : ModeInput := (x, false)
private def rankMode (x : Instance) : ModeInput := (x, true)

noncomputable def meterInstance (x : Instance) : Instance :=
  attachCircuits (meterCircuit (stepMode x), meterCircuit (rankMode x))

private theorem meterStep_eq (x : Instance) (w : Bits) (width : w.length = (meterAxes x).length) :
    (meterInstance x).successor.eval w = meterStep (x, w) :=
  (meterCircuit_correct (stepMode x) w width).2.2.2

private theorem meterValue_eq (x : Instance) (w : Bits) (width : w.length = (meterAxes x).length) :
    (meterInstance x).value w = (wirePosition x w).time := by
  have eval := (meterCircuit_correct (rankMode x) w width).2.2.2
  change LocalOpt.unsigned ((meterInstance x).potential.eval w) = _
  rw [show (meterInstance x).potential.eval w = meterRank (x, w) from eval, wirePosition_rank]

private theorem meterInputWidth (x : Instance) : (meterInstance x).successor.inputWidth = (meterAxes x).length :=
  (meterCircuit_correct (stepMode x) ((meterAxes x).map fun _ => false) (List.length_map _)).2.1

private theorem meter_valid (x : Instance) (valid : x.valid = true) : (meterInstance x).valid = true := by
  let seed := (meterAxes x).map fun _ => false
  have width : seed.length = (meterAxes x).length := List.length_map _
  obtain ⟨succValid, succIn, succOut, succEval⟩ := meterCircuit_correct (stepMode x) seed width
  obtain ⟨potValid, potIn, _, _⟩ := meterCircuit_correct (rankMode x) seed width
  have zero : (meterInstance x).successor.zero = seed := by
    unfold BooleanCircuit.zero
    have shape : (meterInstance x).successor.inputs.length = (meterAxes x).length := succIn
    have units (xs : List Unit) : xs = List.replicate xs.length () := by
      induction xs with
      | nil => rfl
      | cons one tail ih => cases one; simp only [List.length_cons, List.replicate_succ, ← ih]
    have axes : (meterInstance x).successor.inputs = meterAxes x := by
      calc
        (meterInstance x).successor.inputs = List.replicate (meterInstance x).successor.inputs.length () := units _
        _ = List.replicate (meterAxes x).length () := congrArg (fun n => List.replicate n ()) shape
        _ = meterAxes x := (units _).symm
    rw [axes]
  obtain ⟨moved, initial⟩ := meterSource x valid
  simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, zero]
  refine ⟨⟨⟨⟨⟨succValid, succIn.trans succOut.symm⟩, potValid⟩, potIn.trans succIn.symm⟩, ?_⟩, ?_⟩
  · rw [meterStep_eq x seed width]
    exact moved
  · rw [meterValue_eq x seed width, ← wirePosition_rank]
    exact initial

def recoverMeter (input : Instance × Answer) : Answer :=
  let (x, a) := input
  if !x.valid then .invalidInstance else
    match a with
    | .invalidInstance => .invalidInstance
    | .endOrBadStep v => .endOrBadStep (wirePosition x v).vertex
    | .overlappingPotentials v w => recoverOverlap (x, wirePosition x v, wirePosition x w)

private theorem meter_correct (x : Instance) (a : Answer) (h : IsSolution true (meterInstance x) a) :
    IsSolution false x (recoverMeter (x, a)) := by
  cases valid : x.valid with
  | false => simp [recoverMeter, IsSolution, checkWith, valid]
  | true =>
    have syntaxOK := meter_valid x valid
    cases a with
    | invalidInstance => simp [IsSolution, checkWith, syntaxOK] at h
    | endOrBadStep v =>
      simp only [IsSolution, checkWith, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
        ite_true] at h
      have width := h.1.1.2.trans (meterInputWidth x)
      have step := meterStep_eq x v width
      have active := isMeteredVertex_of_step (step ▸ h.1.2.symm)
      have pOK := (Bool.and_eq_true_iff.mp active).2
      cases next : advance (x, wirePosition x v) with
      | none => simpa only [recoverMeter, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          using advance_terminal valid pOK next
      | some p =>
        obtain ⟨after, time⟩ := successor_isMeteredVertex valid active next
        have nextWidth : (meterStep (x, v)).length = (meterAxes x).length :=
          (meterStep_length x v width).trans width
        have bad := h.2
        rw [step, meterStep_eq x _ nextWidth, meterValue_eq x _ nextWidth, meterValue_eq x _ width] at bad
        exact False.elim ((bad.resolve_left (meterStep_active valid after)) time)
    | overlappingPotentials v w =>
      simp only [IsSolution, checkWith, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_true,
        Bool.false_and, Bool.or_false] at h
      have widthV := h.1.1.1.1.1.2.trans (meterInputWidth x)
      have widthW := h.1.1.1.1.2.trans (meterInputWidth x)
      have activeV := isMeteredVertex_of_step ((meterStep_eq x v widthV) ▸ h.1.1.2.symm)
      have activeW := isMeteredVertex_of_step ((meterStep_eq x w widthW) ▸ h.1.2.symm)
      have distinct : wirePosition x v ≠ wirePosition x w := by
        intro same
        apply h.1.1.1.2
        rw [← positionWires_wirePosition x v activeV, ← positionWires_wirePosition x w activeW, same]
      have clocks := h.2
      rw [meterValue_eq x _ widthV, meterValue_eq x _ widthW] at clocks
      simpa only [recoverMeter, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
        recoverOverlap_correct valid (Bool.and_eq_true_iff.mp activeV).2 (Bool.and_eq_true_iff.mp activeW).2
          distinct clocks

ptime_compile_compact [attachCircuits, stepMode, rankMode, recoverMeter]
ptime_encoding meterFrameEncoding : BooleanCircuit × BooleanCircuit
ptime_encoding meterRecoveryEncoding : Instance × Answer

private noncomputable def meterInstanceCertificate :
    @Certificate Instance (fun _ => Instance) Instance.binaryEncoding (fun _ => Instance.binaryEncoding)
      meterInstance := by
  let ports := pairPortsCertificate meterModeEncoding meterInputs meterOutputs meterInputs_tm_certificate
    meterOutputs_tm_certificate
  let synthesize := (specializeCertificate rawMeterCertificate).comp ports
  let frame : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical meterFrameEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++ (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt attachCircuits_tm_certificate).comp
    (PairCertificate.pair (synthesize.comp stepMode_tm_certificate) (synthesize.comp rankMode_tm_certificate))

noncomputable def toPlusOne : Reduction (problem false) (problem true) :=
  Reduction.ofCompiled meterInstance recoverMeter ⟨meterInstanceCertificate⟩
    (PairInput.ofCanonical meterRecoveryEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recoverMeter_tm_certificate⟩ meter_correct

end TFNP.UniqueForwardEOPL
