import TFNP.Data.Circuit.RationalTrace.BoundedWeightCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseRealization

/-! # Attach bounded weight vectors to the continuous staircase instance -/

namespace TFNP.MeteredSubdivision

open PTime PTime.Encoding PTime.TM RationalCircuit ContinuousLocalOpt

def staircaseBoundedInstance (data : ContinuousLocalOpt.InstanceData) : ContinuousLocalOpt.Instance :=
  ⟨data,boundedWeights data.potential,boundedWeights data.update⟩

theorem staircaseBoundedInstance_eq (x : EndOfPotentialLine.Instance) (c : BooleanCircuit)
    (lookup : StencilLookup x c) :
    staircaseBoundedInstance (staircaseInstanceDataFromProbe (x,c)) = staircaseInstanceFromProbe (x,c) := by
  have valid := staircaseInstanceFromProbe_valid x c lookup.valid lookup.inputWidth
  obtain ⟨data,update⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,potential⟩ := Bool.and_eq_true_iff.mp data
  dsimp only [staircaseBoundedInstance,staircaseInstanceFromProbe] at potential update ⊢
  rw [boundedWeights_eq _ potential,boundedWeights_eq _ update]

ptime_encoding staircaseWeightsEncoding : List Nat × List Nat
ptime_encoding staircaseWeightedDataEncoding : InstanceData × List Nat × List Nat

private def staircasePotential (x : InstanceData) : Circuit := x.potential
private def staircaseUpdate (x : InstanceData) : Circuit := x.update
private def weightedInstance (x : InstanceData × List Nat × List Nat) : Instance := ⟨x.1,x.2.1,x.2.2⟩

ptime_compile_compact [staircasePotential, staircaseUpdate, weightedInstance]

noncomputable def staircaseWeightedDataCertificate :
    @Certificate InstanceData (fun _ => Instance) InstanceData.binaryEncoding (fun _ => Instance.binaryEncoding)
      staircaseBoundedInstance := by
  let potential := boundedWeightsCertificate.comp staircasePotential_tm_certificate
  let update := boundedWeightsCertificate.comp staircaseUpdate_tm_certificate
  let weightFrame : PairInput outputPortsEncoding outputPortsEncoding :=
    PairInput.ofCanonical staircaseWeightsEncoding (by
      intro a b
      change constructor 0 (outputPortsEncoding.encode a ++ (outputPortsEncoding.encode b ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let weights := (weightFrame.adapt (Certificate.identity staircaseWeightsEncoding)).comp
    (PairCertificate.pair potential update)
  let dataFrame : PairInput InstanceData.binaryEncoding staircaseWeightsEncoding :=
    PairInput.ofCanonical staircaseWeightedDataEncoding (by
      intro data pair
      change constructor 0 (InstanceData.binaryEncoding.encode data ++ (staircaseWeightsEncoding.encode pair ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (dataFrame.adapt weightedInstance_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity InstanceData.binaryEncoding) weights)

end TFNP.MeteredSubdivision
