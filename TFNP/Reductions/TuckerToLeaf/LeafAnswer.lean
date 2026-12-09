import TFNP.Problems.Leaf
import TFNP.Reductions.TuckerToLeaf.FaceWires
import TFNP.Reductions.TuckerToLeaf.FaceRecovery

/-! # Decode a Leaf vertex and recover a Tucker answer from its face -/

namespace TFNP.Tucker

open PTime.Encoding PTime.TM

def recoverLeafAnswer (input : Instance × Leaf.Answer) : Answer :=
  let (x, answer) := input
  if x.valid .grid then
    match answer with
    | .invalidInstance => .invalidInstance
    | .vertex bits => (recoverFromComplementaryFace (x, decodeFace (x, bits))).getD .invalidInstance
  else .invalidInstance

theorem recoverLeafAnswer_invalid (x : Instance) (invalid : x.valid .grid = false) (answer : Leaf.Answer) :
    IsSolution .grid x (recoverLeafAnswer (x, answer)) := by
  simp [recoverLeafAnswer, invalid, IsSolution, checkWith]

theorem recoverLeafAnswer_of_complement (x : Instance) (valid : x.valid .grid = true) (bits : Bits)
    (faceOK : faceValid x.bounds (decodeFace (x, bits)) = true)
    (complement : (complementaryFacePair (x, decodeFace (x, bits))).isSome = true) :
    IsSolution .grid x (recoverLeafAnswer (x, .vertex bits)) := by
  cases pair : complementaryFacePair (x, decodeFace (x, bits)) with
  | none => simp [pair] at complement
  | some points =>
    rcases points with ⟨p, q⟩
    have found : recoverFromComplementaryFace (x, decodeFace (x, bits)) =
        some (recoverComplement (x, p.zip x.bounds, q.zip x.bounds)) := by simp [recoverFromComplementaryFace, pair]
    simpa only [recoverLeafAnswer, valid, ↓reduceIte, found, Option.getD_some] using
      recoverFromComplementaryFace_correct x valid _ faceOK _ found

ptime_encoding leafRecoveryInputEncoding : Instance × Leaf.Answer
ptime_compile_compact recoverLeafAnswer

noncomputable def recoverLeafCertificate :
    @Certificate (Instance × Leaf.Answer) (fun _ => Answer) (pairEncoding Instance.binaryEncoding Leaf.Answer.binaryEncoding)
      (fun _ => Answer.binaryEncoding) recoverLeafAnswer := by
  let frame : PairInput Instance.binaryEncoding Leaf.Answer.binaryEncoding :=
    PairInput.ofCanonical leafRecoveryInputEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Leaf.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact frame.adapt recoverLeafAnswer_tm_certificate

end TFNP.Tucker
