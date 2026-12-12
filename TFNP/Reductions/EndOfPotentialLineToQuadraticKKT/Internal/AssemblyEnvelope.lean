import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AssemblyTop
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyRecovery

/-! # The complete clipped circuit realizes the perturbed mesa envelope -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation MeteredSubdivision
instance probeTripleNonempty : Nonempty ProbeTriple := by
  obtain ⟨t,mem⟩ := probeTriples_nonempty
  exact ⟨⟨t,mem⟩⟩

noncomputable def assemblyIntercept (x : EndOfPotentialLine.Instance) (offset : Nat → Rat)
    (i : GridAddress (canonicalOracle x (false,false)).scale.intervals) (t : ProbeTriple) (face : Face) : Rat :=
  let sector := addressedParity i
  (sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
    (assemblySectorShift x offset sector) i t).intercept face

private theorem assemblySample_eq (x : EndOfPotentialLine.Instance) (offset : Nat → Rat)
    (i : GridAddress (canonicalOracle x (false,false)).scale.intervals) (t : ProbeTriple) :
    let o := canonicalOracle x (false,false)
    let sector := addressedParity i
    (sampleVariantGrid o.scale.intervals (fun j => (o.gridSample j).gradient) (assemblyIntercept x offset)).samples (i,t) =
      sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
        (assemblySectorShift x offset sector) i t := by
  let o := canonicalOracle x (false,false)
  let sector := addressedParity i
  let sample := sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
    (assemblySectorShift x offset sector) i t
  change (⟨gridPoint i,(o.gridSample i).gradient,fun f => assemblyIntercept x offset i t f⟩ : Sample) = sample
  have gradient : sample.gradient = (o.gridSample i).gradient := rfl
  have point : sample.location = gridPoint i := gridSample_location o i
  have intercept : sample.intercept = fun f => assemblyIntercept x offset i t f := rfl
  rw [← point,← gradient,← intercept]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem assembly_represents (x : EndOfPotentialLine.Instance) (noise : Rat) (nonneg : 0 ≤ noise)
    (small : 67108864*(((2^(canonicalOracle x (false,false)).coefficientWidth.length : Nat) : Rat)+1)^2*noise ≤ 1) :
    RepresentsPerturbedMesa ProbeTriple (canonicalOracle x (false,false)) (assembleMesaCircuit (canonicalSectors x)) noise := by
  let o := canonicalOracle x (false,false)
  let gates := assembleMesaCircuit (canonicalSectors x)
  have ready : CircuitReady 2 gates := assembleMesaCircuit_ready (canonicalSectors x) (canonicalSectors_ready x)
  have ⟨decoder,smallNoise,budget⟩ := oracle_perturbation_budget o noise nonneg small
  intro gs shape perturbations
  let offset := fun j => (gs[j-2]?.map Prod.snd).getD 0
  have bounded : ∀ j, |offset j| ≤ noise := by
    intro j
    dsimp only [offset]
    cases eq : gs[j-2]? with
    | none => simpa only [Option.map_none,Option.getD_none,abs_zero] using nonneg
    | some pair =>
      have member := List.mem_of_getElem? eq
      simpa only [Option.map_some,Option.getD_some] using perturbations pair member
  let intercept := assemblyIntercept x offset
  have accuracy (i : GridAddress o.scale.intervals) (t : ProbeTriple) (f : Face) :
      |intercept i t f-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤ (meshSize o.scale.intervals)^2/8 := by
    let sector := addressedParity i
    exact sectorMesa_accuracy (canonicalOracle x sector) (assemblySector x sector).start offset
      (assemblySectorShift x offset sector) noise bounded (assemblySectorShift_bound x offset sector noise bounded)
      budget i t f
  refine ⟨intercept,accuracy,?_⟩
  intro y inside
  let v := runClipped gs 2 y
  let p : Point := fun j => v j.val
  let orig : Point := fun j => y j.val
  have pEq : p = orig := by
    funext i
    exact runClipped_before gs 2 i.val y i.isLt
  have pBox : InBox p := by rw [pEq]; exact inside
  have orders : CircuitReady 2 (gs.map Prod.fst) := shape.symm ▸ ready
  have laws : GateEquations v offset 2 gates := by
    change GateEquations v offset 2 (assembleMesaCircuit (canonicalSectors x))
    rw [← shape]
    exact GateEquations.attach (runClipped_values gs 2 y orders)
  have ⟨rails,sectors,_,_⟩ := assembly_gateEquations x v offset noise pBox bounded smallNoise laws
  let mesh := meshSize o.scale.intervals
  let steep := 12*(o.scale.intervals : Rat)
  let gradient := fun i : GridAddress o.scale.intervals => (o.gridSample i).gradient
  let grid := sampleVariantGrid o.scale.intervals gradient intercept
  let values := fun sector =>
    sectorValue (canonicalOracle x sector) (assemblySector x sector).start v (assemblySectorShift x offset sector)
  have n : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have steepPos : 0 < steep := by dsimp only [steep]; positivity
  have scale : 12 ≤ steep*mesh := by unfold steep mesh meshSize; field_simp; norm_num
  have regular : grid.Regular mesh := oracle_grid_regular o rfl intercept accuracy
  have far (sector : Parity) (outside : ¬∃ i : GridAddress o.scale.intervals,
      addressedParity i = sector ∧ distanceLE p (gridPoint i) (3*mesh/4)) : values sector < 1/3 := by
    obtain ⟨large,eq,laws⟩ := sectors sector
    rw [eq] at laws
    exact sectorValue_far (canonicalOracle x sector) (assemblySector x sector).start v offset
      (assemblySectorShift x offset sector) noise large (canonicalOracle_positive x sector)
      nonneg smallNoise bounded (assemblySectorShift_bound x offset sector noise bounded) budget decoder pBox rails laws outside
  have near (i : GridAddress o.scale.intervals) (close : distanceLE p (gridPoint i) (3*mesh/4))
      (threshold : Rat) (lo : 1/3 ≤ threshold) (hi : threshold ≤ 2/3) :
      (values (addressedParity i) ≤ threshold ↔
        ∀ t : ProbeTriple, (grid.samples (i,t)).value mesh steep p ≤ threshold) ∧
      (threshold ≤ values (addressedParity i) ↔
        ∃ t : ProbeTriple, threshold ≤ (grid.samples (i,t)).value mesh steep p) := by
    let sector := addressedParity i
    obtain ⟨large,eq,laws⟩ := sectors sector
    rw [eq] at laws
    have equivalences := sectorValue_near (canonicalOracle x sector) (assemblySector x sector).start v offset
      (assemblySectorShift x offset sector) noise large (canonicalOracle_positive x sector)
      nonneg smallNoise bounded (assemblySectorShift_bound x offset sector noise bounded) decoder
      pBox rails laws i rfl close threshold lo hi
    have same (t : ProbeTriple) : grid.samples (i,t) =
        sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
          (assemblySectorShift x offset sector) i t := assemblySample_eq x offset i t
    change (values (addressedParity i) ≤ threshold ↔ ∀ t : ProbeTriple,
      (sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
        (assemblySectorShift x offset sector) i t).value mesh steep p ≤ threshold) ∧
      (threshold ≤ values (addressedParity i) ↔ ∃ t : ProbeTriple, threshold ≤
        (sectorMesa (canonicalOracle x sector) (assemblySector x sector).start offset
          (assemblySectorShift x offset sector) i t).value mesh steep p) at equivalences
    simpa only [same] using equivalences
  have global : sectorMaximum values = grid.envelope mesh steep p :=
    sectorMaximum_eq_envelope o.scale.intervals (mesaScale_intervals_pos o) gradient intercept steep steepPos scale p
      pBox regular values far near
  have output : v (gates.length+1) = clip (1-sectorMaximum values) :=
    assembly_top x v offset noise pBox bounded smallNoise laws
  have ⟨lower,upper⟩ := variantEnvelope_range o.scale.intervals (mesaScale_intervals_pos o) gradient intercept
    steep steepPos.le p pBox regular
  change 1/3 ≤ grid.envelope mesh steep p at lower
  change grid.envelope mesh steep p ≤ 2/3 at upper
  change v (gates.length+1) = 1-grid.envelope mesh steep orig
  rw [output,global,clip,min_eq_right (by linarith only [lower]),max_eq_right (by linarith only [upper]),pEq]

end TFNP.QuadraticKKT.StaircaseSmoothing
