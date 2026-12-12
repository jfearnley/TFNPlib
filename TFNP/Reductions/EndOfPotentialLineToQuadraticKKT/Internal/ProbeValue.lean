import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaProbeValue
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeCircuitSemantics
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePerturbationBudget

/-! # Values and intercept errors of a complete probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing Mesa MeteredSubdivision

noncomputable def probeSample (o : MesaOracle) (base : Nat) (offset : Nat → Rat)
    (i : GridAddress o.scale.intervals) : Sample :=
  let input := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
  perturbedProbeSample o input.1 (4,2,3) input.2 offset (offset 4,offset 2,offset 3) i

noncomputable def probeBufferWire (o : MesaOracle) (base : Nat) : Nat :=
  let input := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
  (mesaPlaneMinimum o input.1 (4,2,3) input.2).next+1

theorem probeValue_bounds (o : MesaOracle) (base probe : Nat) (v offset : Nat → Rat) (noise : Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length) (small : noise ≤ 1/8)
    (bounded : ∀ j, |offset j| ≤ noise)
    (steps : GateEquations v offset base (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe base).gates) :
    1/4-noise ≤ v (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe base).output ∧
      v (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe base).output ≤ 3/4+noise := by
  let plan := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
  have ⟨largePlan,available,_⟩ := probePlaneInput_scope o base large positive
  change 4 < plan.1 at largePlan
  have ⟨out,localSteps⟩ := probeBlock_plane_tail o _ probe base v offset steps
  let bank := planeBank plan.1 (4,2,3) o.coefficientWidth.length plan.2
  have last := planeBank_end plan.1 (4,2,3) o.coefficientWidth.length plan.2
    (by omega) ⟨largePlan,(by decide : 2 < 4).trans largePlan,(by decide : 3 < 4).trans largePlan⟩ available
  have finish :
      (minBlock bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).next =
        bank.2.1+(minBlock bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).gates.length := by
    change (compareBlock false bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).next =
      bank.2.1+(compareBlock false bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).gates.length
    rw [compareBlock_next,compareBlock_length]
  rw [out]
  exact (evaluateMesaBlock_output o v offset plan.1 (4,2,3) plan.2 noise small bounded localSteps last finish).2

theorem probeValue_exact (o : MesaOracle) (base : Nat) (probe : Probe) (v offset : Nat → Rat)
    (noise : Rat) (large : 4 < base) (positive : 0 < o.addressWidth.length)
    (nonneg : 0 ≤ noise) (small : noise ≤ 1/1024) (decoder : (4096*(o.count : Rat)^2)*noise ≤ 1)
    (bounded : ∀ j, |offset j| ≤ noise) (inside : InBox (fun j => v j.val))
    (rails : v 4 = 1/2+offset 4 ∧ v 2 = 1/4+v 0/4+offset 2 ∧ v 3 = 1/4+v 1/4+offset 3)
    (safe : o.ProbeReliable (fun j => v j.val) probe)
    (steps : GateEquations v offset base (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe.val base).gates) :
    let i := o.probeCenter (fun j => v j.val) inside probe
    v (probeBlock o (mesaOracleCircuit o).assembleNandNetlist probe.val base).output =
      1/4+clip ((probeSample o base offset i).value (meshSize o.scale.intervals)
        (12*(o.scale.intervals : Rat)) (fun j => v j.val))/2+offset (probeBufferWire o base) := by
  let plan := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
  let i := o.probeCenter (fun j => v j.val) inside probe
  have ⟨planLarge,available,_⟩ := probePlaneInput_scope o base large positive
  change 4 < plan.1 at planLarge
  have ⟨out,localSteps⟩ := probeBlock_plane_tail o _ probe.val base v offset steps
  have word := probeBlock_plane_bits o base probe v offset large positive noise nonneg
    (by linarith only [small]) decoder bounded inside safe steps
  dsimp only
  rw [out]
  exact evaluateReliableMesa o i v offset plan.1 (4,2,3) plan.2 (offset 4,offset 2,offset 3) noise
    (by omega) ⟨planLarge,(by decide : 2 < 4).trans planLarge,(by decide : 3 < 4).trans planLarge⟩ available (inside 0) (inside 1) rails
    ⟨bounded 4,bounded 2,bounded 3⟩ word bounded small localSteps

theorem probeSample_intercept_bound (o : MesaOracle) (base : Nat) (offset : Nat → Rat) (noise : Rat)
    (i : GridAddress o.scale.intervals) (face : Face) (bounded : ∀ j, |offset j| ≤ noise)
    (budget : 1024*((2^o.coefficientWidth.length : Nat) : Rat)*noise ≤ (meshSize o.scale.intervals)^2/65536) :
    |(probeSample o base offset i).intercept face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤
      (meshSize o.scale.intervals)^2/8192 := by
  let plan := probePlaneInput o (mesaOracleCircuit o).assembleNandNetlist base
  let bump := mesaFaceError o plan.1 (4,2,3) plan.2 offset (offset 4,offset 2,offset 3) i face
  let discrepancy := (o.gridSample i).intercept face-o.scale.height (staircasePicture o.source) (gridPoint i)
  have error : |bump| ≤ 128*((2^o.coefficientWidth.length : Nat) : Rat)*noise :=
    mesaFaceError_bound o plan.1 (4,2,3) plan.2 offset (offset 4,offset 2,offset 3) noise i face bounded
      ⟨bounded 4,bounded 2,bounded 3⟩
  have original : |discrepancy| ≤ 1/(o.scale.precision : Rat) := (gridSample_error o i).2 face
  have sum := abs_add_le discrepancy bump
  change |(o.gridSample i).intercept face+bump-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤ _
  rw [show (o.gridSample i).intercept face+bump-o.scale.height (staircasePicture o.source) (gridPoint i) =
    discrepancy+bump by unfold discrepancy; ring]
  nlinarith only [sum,error,original,budget,oracle_rounding_budget o,sq_nonneg (meshSize o.scale.intervals)]

end TFNP.QuadraticKKT.Backpropagation
