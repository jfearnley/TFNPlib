import TFNP.Problems.RestrictedPolymatrixWSNE

/-! # PTime verifier for fixed-tolerance degree-three polymatrix WSNE -/

namespace TFNP.RestrictedPolymatrixWSNE

open PTime PTime.Encoding PTime.TM

structure Request where
  tolerance : Rational
  data : GameData
  profile : Answer
  deriving BinaryEncoding

def checkRequest (r : Request) : Bool := checkCanonical r.tolerance r.data r.profile

ptime_compile_compact checkRequest

private def requestFor (ε : Rational) (p : Instance × Answer) : Request := ⟨ε.normalize, p.1.val, p.2⟩

@[instance_reducible] private def requestInputEncoding (ε : Rational) :
    BinaryEncoding (Instance × Answer) where
  encode p := Request.binaryEncoding.encode (requestFor ε p)
  encode_injective x y same := by
    have eq := Request.binaryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg Request.data eq)) (congrArg Request.profile eq)

private def requestPrefix (ε : Rational) : Bits := false :: Rational.binaryEncoding.encode ε.normalize

private theorem requestLayout (ε : Rational) (x : Instance) (a : Answer) :
    (requestInputEncoding ε).encode (x, a) =
      requestPrefix ε ++ (instanceEncoding.encode x ++ matrixProfileEncoding.encode a) := by
  change constructor 0 (Rational.binaryEncoding.encode ε.normalize ++
    (GameData.binaryEncoding.encode x.val ++ (matrixProfileEncoding.encode a ++ []))) =
      (false :: Rational.binaryEncoding.encode ε.normalize) ++
        (GameData.binaryEncoding.encode x.val ++ matrixProfileEncoding.encode a)
  simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]

private def requestInput (ε : Rational) : PairInput instanceEncoding matrixProfileEncoding where
  encoding := requestInputEncoding ε
  assemble := (PairBits.scanner true true (requestPrefix ε)).translate
  certified := ⟨(PairBits.scanner true true (requestPrefix ε)).certificate⟩
  agrees x a := by
    rw [PairBits.translate_frame, requestLayout]
    simp only [↓reduceIte, List.append_assoc]

/-- Fix the tolerance by putting its normalized encoding in the input assembler. The
same compiled checker handles the data and profile for every tolerance. -/
def verifier (ε : Rational) : Verifier (problem ε) where
  check p := check ε p.1.val p.2
  input := requestInput ε
  certified := ⟨retypeCertificate (c := requestInputEncoding ε) checkRequest_tm_certificate (requestFor ε)
    (fun p => check ε p.1.val p.2) (fun _ => rfl) (fun _ => rfl)⟩
  correct _ _ := Iff.rfl

end TFNP.RestrictedPolymatrixWSNE

namespace TFNP

def restrictedPolymatrixWSNE (ε : Rational) : FNPProblem :=
  ⟨RestrictedPolymatrixWSNE.problem ε, ⟨RestrictedPolymatrixWSNE.verifier ε⟩⟩

end TFNP
