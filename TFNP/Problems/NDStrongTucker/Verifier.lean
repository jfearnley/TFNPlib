import TFNP.Problems.NDStrongTucker
import TFNP.Problems.Tucker.Verifier

/-! # Polynomial-time verification on the eight-position Strong Tucker grid -/

namespace TFNP.NDStrongTucker

open PTime.Encoding PTime.TM

private def shape (input : Instance × Answer) : Bool × Bool :=
  (validShape input.1, match input.2 with | .invalidInstance => true | _ => false)

private def accept (input : (Bool × Bool) × Bool) : Bool :=
  let ((eight, malformed), strong) := input
  if malformed then !eight || strong else eight && strong

private theorem accept_eq (input : Instance × Answer) :
    accept (shape input, Tucker.checkWith .strong input) = check input := by
  obtain ⟨x, answer⟩ := input
  cases answer <;> simp [shape, accept, check, valid, Tucker.checkWith, Bool.not_and]

ptime_encoding shapeEncoding : Bool × Bool
ptime_encoding acceptEncoding : (Bool × Bool) × Bool
ptime_compile_compact [shape as checkGridShape, accept as combineChecks]

noncomputable def verifier : Verifier problem where
  check := check
  input := (Tucker.verifier .strong).input
  certified := by
    let frame : PairInput shapeEncoding boolBinaryEncoding :=
      PairInput.ofCanonical acceptEncoding (by
        intro flags strong
        change constructor 0 (shapeEncoding.encode flags ++ (BinaryEncoding.encode strong ++ [])) = _
        simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
    obtain ⟨strong⟩ := (Tucker.verifier .strong).certified
    let both := PairCertificate.pair checkGridShape_tm_certificate strong
    exact funext accept_eq ▸ ⟨(frame.adapt combineChecks_tm_certificate).comp both⟩
  correct _ _ := Iff.rfl

end TFNP.NDStrongTucker

namespace TFNP

def ndStrongTucker : FNPProblem := ⟨NDStrongTucker.problem, ⟨NDStrongTucker.verifier⟩⟩

end TFNP
