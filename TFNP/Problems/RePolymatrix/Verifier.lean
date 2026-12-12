import TFNP.Problems.RePolymatrix.Certificate

/-! # PTime verifier for restricted polymatrix with integer payoffs -/

namespace TFNP.RePolymatrix

open PTime PTime.Encoding PTime.TM
open RestrictedPolymatrixWSNE (Request GameData matrixProfileEncoding)

private def requestFor (ε : Rational) (p : Instance × Answer) : Request := ⟨ε.normalize, p.1.val, p.2⟩

@[instance_reducible] private def requestEncoding (ε : Rational) : BinaryEncoding (Instance × Answer) where
  encode p := Request.binaryEncoding.encode (requestFor ε p)
  encode_injective x y same := by
    have eq := Request.binaryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg Request.data eq)) (congrArg Request.profile eq)

private def requestPrefix (ε : Rational) : Bits := false :: Rational.binaryEncoding.encode ε.normalize

private theorem requestLayout (ε : Rational) (x : Instance) (a : Answer) :
    (requestEncoding ε).encode (x, a) =
      requestPrefix ε ++ (instanceEncoding.encode x ++ matrixProfileEncoding.encode a) := by
  change constructor 0 (Rational.binaryEncoding.encode ε.normalize ++
    (GameData.binaryEncoding.encode x.val ++ (matrixProfileEncoding.encode a ++ []))) =
      (false :: Rational.binaryEncoding.encode ε.normalize) ++
        (GameData.binaryEncoding.encode x.val ++ matrixProfileEncoding.encode a)
  simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]

private def requestInput (ε : Rational) : PairInput instanceEncoding matrixProfileEncoding where
  encoding := requestEncoding ε
  assemble := (PairBits.scanner true true (requestPrefix ε)).translate
  certified := ⟨(PairBits.scanner true true (requestPrefix ε)).certificate⟩
  agrees x a := by
    rw [PairBits.translate_frame, requestLayout]
    simp only [↓reduceIte, List.append_assoc]

def verifier (ε : Rational) : Verifier (problem ε) where
  check p := check ε p.1.val p.2
  input := requestInput ε
  certified := ⟨retypeCertificate (c := requestEncoding ε) rePolymatrixRequest_tm_certificate (requestFor ε)
    (fun p => check ε p.1.val p.2) (fun _ => rfl) (fun _ => rfl)⟩
  correct _ _ := Iff.rfl

end TFNP.RePolymatrix

namespace TFNP

def rePolymatrix (ε : Rational) : FNPProblem :=
  ⟨RePolymatrix.problem ε, ⟨RePolymatrix.verifier ε⟩⟩

end TFNP
