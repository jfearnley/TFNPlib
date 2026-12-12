import TFNP.Problems.PolymatrixWSNE

/-! # PTime verifier for fixed-tolerance polymatrix WSNE -/

namespace TFNP.PolymatrixWSNE

open PTime PTime.Encoding PTime.TM Polymatrix

structure Request where
  tolerance : Rational
  game : Game
  profile : Answer
  deriving BinaryEncoding

def checkRequest (r : Request) : Bool := checkCanonical r.tolerance r.game r.profile

ptime_compile_compact checkRequest

private def requestFor {admissible : Game → Prop} (ε : Rational)
    (p : {g : Game // admissible g} × Answer) : Request :=
  ⟨ε.normalize, p.1.val, p.2⟩

@[instance_reducible] private def requestEncoding (admissible : Game → Prop) (ε : Rational) :
    BinaryEncoding ({g : Game // admissible g} × Answer) where
  encode p := Request.binaryEncoding.encode (requestFor ε p)
  encode_injective x y same := by
    have eq := Request.binaryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg Request.game eq)) (congrArg Request.profile eq)

private def prefixBits (ε : Rational) : Bits := false :: Rational.binaryEncoding.encode ε.normalize

private theorem requestLayout {admissible : Game → Prop} (ε : Rational)
    (g : {g : Game // admissible g}) (p : Answer) :
    (requestEncoding admissible ε).encode (g, p) =
      prefixBits ε ++ ((instanceEncodingFor admissible).encode g ++ probabilityProfileEncoding.encode p) := by
  change constructor 0 (Rational.binaryEncoding.encode ε.normalize ++
    (Game.binaryEncoding.encode g.val ++ (probabilityProfileEncoding.encode p ++ []))) =
      (false :: Rational.binaryEncoding.encode ε.normalize) ++
        (Game.binaryEncoding.encode g.val ++ probabilityProfileEncoding.encode p)
  simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]

private def requestInput (admissible : Game → Prop) (ε : Rational) :
    PairInput (instanceEncodingFor admissible) probabilityProfileEncoding where
  encoding := requestEncoding admissible ε
  assemble := (PairBits.scanner true true (prefixBits ε)).translate
  certified := ⟨(PairBits.scanner true true (prefixBits ε)).certificate⟩
  agrees g p := by
    rw [PairBits.translate_frame, requestLayout]
    simp only [↓reduceIte, List.append_assoc]

/-- The input assembler supplies the fixed tolerance in canonical form. -/
def verifierFor (admissible : Game → Prop) (ε : Rational) : Verifier (problemFor admissible ε) where
  check p := check ε p.1.val p.2
  input := requestInput admissible ε
  certified := ⟨retypeCertificate (c := requestEncoding admissible ε) checkRequest_tm_certificate
    (requestFor ε) (fun p => check ε p.1.val p.2) (fun _ => rfl) (fun _ => rfl)⟩
  correct _ _ := Iff.rfl

def verifier (ε : Rational) : Verifier (problem ε) := verifierFor WellFormed ε

end TFNP.PolymatrixWSNE

namespace TFNP

def polymatrixWSNE (ε : Rational) : FNPProblem :=
  ⟨PolymatrixWSNE.problem ε, ⟨PolymatrixWSNE.verifier ε⟩⟩

end TFNP
