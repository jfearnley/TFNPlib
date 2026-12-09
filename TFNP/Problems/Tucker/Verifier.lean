import TFNP.Problems.Tucker
import TFNP.Core.ConstantCertificate

/-! # Polynomial-time verification for Tucker and Strong Tucker -/

namespace TFNP.Tucker

open PTime.Encoding PTime.TM

def check (input : Variant × Instance × Answer) : Bool := checkWith input.1 input.2

ptime_encoding checkInputEncoding : Instance × Answer
ptime_encoding checkFrameEncoding : Variant × Instance × Answer
ptime_compile check

private def inputFrame : PairInput Instance.binaryEncoding Answer.binaryEncoding :=
  PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

noncomputable def verifier (variant : Variant) : Verifier (problem variant) where
  check := checkWith variant
  input := inputFrame
  certified := by
    let frame : PairInput Variant.binaryEncoding checkInputEncoding :=
      PairInput.ofCanonical checkFrameEncoding (by
        intro t x
        change constructor 0 (Variant.binaryEncoding.encode t ++ (checkInputEncoding.encode x ++ [])) = _
        simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
    let tag := LinearFixpoint.constantCertificate checkInputEncoding Variant.binaryEncoding variant
    exact ⟨(frame.adapt check_tm_certificate).comp (PairCertificate.pair tag (Certificate.identity checkInputEncoding))⟩
  correct _ _ := Iff.rfl

end TFNP.Tucker

namespace TFNP

def tucker : FNPProblem := ⟨Tucker.problem .grid, ⟨Tucker.verifier .grid⟩⟩
def twoDimensionalTucker : FNPProblem := ⟨Tucker.problem .square, ⟨Tucker.verifier .square⟩⟩
def strongTucker : FNPProblem := ⟨Tucker.problem .strong, ⟨Tucker.verifier .strong⟩⟩
def twoDimensionalStrongTucker : FNPProblem := ⟨Tucker.problem .strongSquare, ⟨Tucker.verifier .strongSquare⟩⟩

end TFNP
