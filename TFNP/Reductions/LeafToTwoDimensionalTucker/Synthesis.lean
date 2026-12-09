import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.LeafToTwoDimensionalTucker.LabelCertificates
import TFNP.Reductions.LeafToTwoDimensionalTucker.SquareSolutions

/-! # Synthesizing the labeling circuit for the Leaf routing grid -/

namespace TFNP.LeafToTwoDimensionalTucker

open PTime PTime.Encoding PTime.TM ProgramCircuit

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private noncomputable def rawLabelCertificate :
    @Certificate (Leaf.Instance × Bits) (fun _ => Bits) leafSquareLabelInputEncoding
      (fun _ => Raw.encoding) labelBits :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp leafSquareLabel_tm_certificate

attribute [local irreducible] rawLabelCertificate

private def squarePorts (x : Leaf.Instance) : Ports :=
  pairPorts (Leaf.Instance.binaryEncoding.encode x, squareInputs x, squareOutputs x)

noncomputable def squareCircuit (x : Leaf.Instance) : BooleanCircuit := specialize rawLabelCertificate (squarePorts x)

noncomputable def buildSquare (x : Leaf.Instance) : Tucker.Instance := attachSquare (x, squareCircuit x)

theorem squareCircuit_correct (x : Leaf.Instance) (p : Bits) (width : p.length = (squareInputs x).length) :
    (squareCircuit x).valid = true ∧ (squareCircuit x).inputWidth = (squareInputs x).length ∧
      (squareCircuit x).outputWidth = 2 ∧ (squareCircuit x).eval p = labelBits (x, p) := by
  have stream : leafSquareLabelInputEncoding.encode (x, p) = (squarePorts x).header ++ encodeList encodeBool p := by
    change constructor 0 (Leaf.Instance.binaryEncoding.encode x ++ (vertexEncoding.encode p ++ [])) = _
    simp only [constructor, encodeNat_zero, squarePorts, pairPorts, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  have outputs : (labelBits (x, p)).length = (squarePorts x).outputs.length := labelBits_length x p
  exact specialize_correct rawLabelCertificate (squarePorts x) x p width outputs stream

theorem buildSquare_valid (x : Leaf.Instance) : (buildSquare x).valid .square = true := by
  let seed := (squareInputs x).map fun _ => false
  obtain ⟨syntaxOK, inputWidth, outputWidth, _⟩ := squareCircuit_correct x seed (List.length_map _)
  have positive : 0 < gridBound x := by
    unfold gridBound tileWidth tileCount
    omega
  have width := inputWidth.trans (squareInputs_length x (squareCircuit x))
  simp [buildSquare, Tucker.Instance.valid, attachSquare, squareBounds, Tucker.Variant.usesSquare,
    positive, syntaxOK, width, outputWidth]

theorem correct (x : Leaf.Instance) (answer : Tucker.Answer)
    (solution : Tucker.IsSolution .square (buildSquare x) answer) : Leaf.IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · apply recover_correct x (squareCircuit x) answer valid (buildSquare_valid x) _ solution
    intro p fits
    simp only [Tucker.pointValid, Bool.and_eq_true, beq_iff_eq] at fits
    have circuitLength := (squareCircuit_correct x ((squareInputs x).map fun _ => false) (List.length_map _)).2.1
    exact (squareCircuit_correct x p (fits.1.trans circuitLength)).2.2.2
  · cases answer <;> simp [recover, Leaf.IsSolution, Leaf.check, valid]

ptime_encoding squareAttachmentEncoding : Leaf.Instance × BooleanCircuit

noncomputable def buildSquareCertificate :
    @Certificate Leaf.Instance (fun _ => Tucker.Instance) Leaf.Instance.binaryEncoding
      (fun _ => Tucker.Instance.binaryEncoding) buildSquare := by
  let ports := pairPortsCertificate Leaf.Instance.binaryEncoding squareInputs squareOutputs
    leafSquareInputs_tm_certificate leafSquareOutputs_tm_certificate
  let circuit := (specializeCertificate rawLabelCertificate).comp ports
  let pair : PairInput Leaf.Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical squareAttachmentEncoding (by
      intro x c
      change constructor 0 (Leaf.Instance.binaryEncoding.encode x ++
        (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  exact (pair.adapt attachLeafSquare_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity Leaf.Instance.binaryEncoding) circuit)

def recoveryFrame : PairInput Leaf.Instance.binaryEncoding Tucker.Answer.binaryEncoding :=
  PairInput.ofCanonical leafFromTuckerInputEncoding (by
    intro x answer
    change constructor 0 (Leaf.Instance.binaryEncoding.encode x ++
      (Tucker.Answer.binaryEncoding.encode answer ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

end TFNP.LeafToTwoDimensionalTucker
