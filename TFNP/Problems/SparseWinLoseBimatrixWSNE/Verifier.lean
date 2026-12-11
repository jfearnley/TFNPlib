import TFNP.Problems.SparseWinLoseBimatrixWSNE

/-! # PTime verifier for well-supported sparse win–lose equilibria -/

namespace TFNP.SparseWinLoseBimatrixWSNE

open PTime.Encoding Polymatrix
open BimatrixNash (Data)

ptime_compile checkSupportedProfile as sparseGameSupported

ptime_encoding checkInputEncoding : Data × Answer

def checkPair (input : Data × Answer) : Bool :=
  check input.1 input.2

ptime_compile_compact checkPair

@[instance_reducible] private def verifierEncoding (admissible : Data → Prop) :
    BinaryEncoding ({x : Data // admissible x} × Answer) where
  encode p := checkInputEncoding.encode (p.1.val, p.2)
  encode_injective x y same := by
    have eq := checkInputEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg (fun p : Data × Answer => p.1) eq))
      (congrArg (fun p : Data × Answer => p.2) eq)

def verifierFor (admissible : Data → Prop) : Verifier (problemFor admissible) where
  check p := check p.1.val p.2
  input := PairInput.ofCanonical (verifierEncoding admissible) (by
    intro x p
    change constructor 0 (Data.binaryEncoding.encode x.val ++
      (probabilityProfileEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨retypeCertificate (c := verifierEncoding admissible) checkPair_tm_certificate
    (fun p => (p.1.val, p.2)) (fun p => check p.1.val p.2) (fun _ => rfl) (fun _ => rfl)⟩
  correct _ _ := Iff.rfl

def verifier (accuracy : Nat → Rat) : Verifier (problem accuracy) :=
  verifierFor (SparseWinLoseBimatrix.WellFormed accuracy)

end TFNP.SparseWinLoseBimatrixWSNE

namespace TFNP

def sparseWinLoseBimatrixWSNE (accuracy : Nat → Rat) : FNPProblem :=
  ⟨SparseWinLoseBimatrixWSNE.problem accuracy, ⟨SparseWinLoseBimatrixWSNE.verifier accuracy⟩⟩

end TFNP
