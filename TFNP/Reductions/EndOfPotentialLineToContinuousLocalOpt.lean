import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.AnswerRecoveryCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseProbeMapCertificate
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseWeightedInstance

/-!
# EndOfPotentialLine reduces to ContinuousLocalOpt

The instance map embeds a metered directed line as a staircase. Five
shifted probes evaluate its grid interpolation through a Boolean stencil
circuit. An accepted continuous answer identifies an original endpoint.

## References

Hubáček and Yogev, §5 of
[Hardness of Continuous Local Search](https://eccc.weizmann.ac.il/report/2016/063/revision/1/download/).
-/

namespace TFNP

open PTime PTime.Encoding PTime.TM MeteredSubdivision

attribute [local irreducible] staircaseProbeCircuit

private theorem probeAddress_length (n v : Nat) : (gridAddress n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ width ih =>
    by_cases hi : 2^width ≤ v <;> simp only [gridAddress,hi,↓reduceIte,List.length_cons,ih]

theorem staircaseProbe_lookup (x : EndOfPotentialLine.Instance) : StencilLookup x (staircaseProbeCircuit x) := by
  let arbitrary : Bits := List.replicate (staircaseProbeAxes x).length false
  obtain ⟨valid,width,output,_⟩ := staircaseProbeCircuit_correct x arbitrary (List.length_replicate ..)
  refine ⟨valid,width.trans (staircaseProbeAxes_length x),output,?_⟩
  intro a b fitA fitB
  let wires := gridAddress (staircaseProbeWidth x) a ++ gridAddress (staircaseProbeWidth x) b
  have width : wires.length = (staircaseProbeAxes x).length := by
    simp only [wires,List.length_append,probeAddress_length,staircaseProbeAxes_length,two_mul]
  exact (staircaseProbeCircuit_correct x wires width).2.2.2.trans (runStaircaseProbe_correct x a b fitA fitB)

noncomputable def staircaseInstance (x : EndOfPotentialLine.Instance) : ContinuousLocalOpt.Instance :=
  staircaseBoundedInstance (staircaseInstanceDataFromProbe (x,staircaseProbeCircuit x))

private noncomputable def staircaseMapCertificate :
    @Certificate EndOfPotentialLine.Instance (fun _ => ContinuousLocalOpt.Instance)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => ContinuousLocalOpt.Instance.binaryEncoding)
      staircaseInstance := by
  let frame : PairInput EndOfPotentialLine.Instance.binaryEncoding BooleanCircuit.binaryEncoding :=
    PairInput.ofCanonical staircaseCircuitInputEncoding (by
      intro x c
      change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
        (BooleanCircuit.binaryEncoding.encode c ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let assembled := staircaseWeightedDataCertificate.comp staircaseInstanceDataFromProbe_tm_certificate
  exact (frame.adapt assembled).comp
    (PairCertificate.pair (Certificate.identity EndOfPotentialLine.Instance.binaryEncoding) staircaseProbeCircuitCertificate)

private noncomputable def staircaseAnswerFrame :
    PairInput EndOfPotentialLine.Instance.binaryEncoding ContinuousLocalOpt.AnswerData.binaryEncoding :=
  PairInput.ofCanonical staircaseRecoveryEncoding (by
    intro x a
    change constructor 0 (EndOfPotentialLine.Instance.binaryEncoding.encode x ++
      (ContinuousLocalOpt.AnswerData.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

noncomputable def endOfPotentialLineToContinuousLocalOptReduction :
    Reduction EndOfPotentialLine.problem ContinuousLocalOpt.problem where
  map := staircaseInstance
  recover := recoverStaircaseAnswer
  map_certified := ⟨staircaseMapCertificate⟩
  recover_certified := ⟨staircaseAnswerFrame.adapt recoverStaircaseAnswer_tm_certificate⟩
  correct x a accepted := by
    have realizes : RealizesStaircase x (staircaseInstance x) := by
      change RealizesStaircase x
        (staircaseBoundedInstance (staircaseInstanceDataFromProbe (x,staircaseProbeCircuit x)))
      rw [staircaseBoundedInstance_eq x _ (staircaseProbe_lookup x)]
      exact staircaseInstance_realizes x _ (staircaseProbe_lookup x)
    exact recoverStaircaseAnswer_correct x (staircaseInstance x) (fun _ => realizes) a accepted

end TFNP
