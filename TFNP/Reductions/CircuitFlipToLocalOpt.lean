import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Problems.LocalOpt
import TFNP.Reductions.CircuitFlipToLocalOpt.Move

/-! # CircuitFlip reduces to LocalOpt by taking an improving flip -/

namespace TFNP.CircuitFlip

open PTime PTime.Encoding PTime.TM ProgramCircuit

ptime_encoding nextInputEncoding : Instance × Bits

private noncomputable def nextCertificate :
    @Certificate (Instance × Bits) (fun _ => Bits) nextInputEncoding (fun _ => Raw.encoding) next :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp next_tm_certificate

private def ports (c : Instance) : Ports :=
  pairPorts (BooleanCircuit.binaryEncoding.encode c, c.inputs, c.inputs)

private def axes (c : Instance) : List Unit := c.inputs
private def attach (input : BooleanCircuit × Instance) : LocalOpt.Instance := ⟨input.1, input.2⟩

noncomputable def toLocalOptInstance (c : Instance) : LocalOpt.Instance :=
  attach (specialize nextCertificate (ports c), c)

theorem nextCircuit_correct (c : Instance) (v : Bits) (w : v.length = c.inputWidth) :
    (toLocalOptInstance c).next.valid = true ∧
      (toLocalOptInstance c).next.inputWidth = c.inputWidth ∧
      (toLocalOptInstance c).next.outputWidth = c.inputWidth ∧
      (toLocalOptInstance c).next.eval v = next (c, v) := by
  have encode : nextInputEncoding.encode (c, v) = (ports c).header ++ encodeList encodeBool v := by
    change constructor 0 (BooleanCircuit.binaryEncoding.encode c ++ (vertexEncoding.encode v ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct nextCertificate (ports c) c v w ((next_length c v).trans w) encode

theorem toLocalOptInstance_valid (c : Instance) (valid : c.valid = true) :
    (toLocalOptInstance c).valid = true := by
  obtain ⟨syntaxOK, input, output, _⟩ := nextCircuit_correct c c.zero c.zero_length
  simp only [LocalOpt.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨syntaxOK, input.trans output.symm⟩, valid⟩, input.symm⟩

def recover (input : Instance × LocalOpt.Answer) : Answer :=
  let (c, answer) := input
  if c.valid then
    match answer with
    | .invalidInstance => .invalidInstance
    | .vertex v => .assignment v
  else .invalidInstance

theorem toLocalOpt_correct (c : Instance) (a : LocalOpt.Answer)
    (accepted : LocalOpt.IsSolution (toLocalOptInstance c) a) : IsSolution c (recover (c, a)) := by
  cases valid : c.valid with
  | false => simp [recover, IsSolution, check, valid]
  | true =>
    have targetValid := toLocalOptInstance_valid c valid
    cases a with
    | invalidInstance => simp [LocalOpt.IsSolution, LocalOpt.check, targetValid] at accepted
    | vertex v =>
      simp only [LocalOpt.IsSolution, LocalOpt.check, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at accepted
      have inputWidth := (nextCircuit_correct c c.zero c.zero_length).2.1
      have width : v.length = c.inputWidth := accepted.1.2.trans inputWidth
      have step := (nextCircuit_correct c v width).2.2.2
      have descend := accepted.2
      rw [step] at descend
      simp only [recover, valid, ↓reduceIte, isSolution_assignment]
      exact ⟨trivial, width, next_optimal c v descend⟩

ptime_compile_compact [axes, attach, recover]
ptime_encoding attachEncoding : BooleanCircuit × Instance
ptime_encoding recoverEncoding : Instance × LocalOpt.Answer

private noncomputable def instanceCertificate :
    @Certificate Instance (fun _ => LocalOpt.Instance) BooleanCircuit.binaryEncoding
      (fun _ => LocalOpt.Instance.binaryEncoding) toLocalOptInstance := by
  let plan := pairPortsCertificate BooleanCircuit.binaryEncoding axes axes axes_tm_certificate axes_tm_certificate
  let constructed := (specializeCertificate nextCertificate).comp plan
  let frame : PairInput BooleanCircuit.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical attachEncoding (by
      intro a b
      change constructor 0 (BooleanCircuit.binaryEncoding.encode a ++
        (BooleanCircuit.binaryEncoding.encode b ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (frame.adapt attach_tm_certificate).comp
    (PairCertificate.pair constructed (Certificate.identity BooleanCircuit.binaryEncoding))

noncomputable def toLocalOpt : Reduction problem LocalOpt.problem :=
  Reduction.ofCompiled toLocalOptInstance recover ⟨instanceCertificate⟩
    (PairInput.ofCanonical recoverEncoding (by
      intro c a
      change constructor 0 (BooleanCircuit.binaryEncoding.encode c ++
        (LocalOpt.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recover_tm_certificate⟩ toLocalOpt_correct

end TFNP.CircuitFlip

namespace TFNP

noncomputable abbrev circuitFlipToLocalOptReduction := CircuitFlip.toLocalOpt

end TFNP
