import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityCircuit
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MedianNormalization

/-! # Compare each parity sector to its nearby mesa variants -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa StaircaseSmoothing MeteredSubdivision

noncomputable def sectorValue (o : MesaOracle) (base : Nat) (v : Nat → Rat) (shift : Rat) : Rat :=
  2*v (parityBlock o (mesaOracleCircuit o) base).output-1/2+shift

noncomputable def sectorLeafOffset (o : MesaOracle) (base : Nat) (offset : Nat → Rat) (shift : Rat)
    (t : ProbeTriple) (j : Probe) : Rat :=
  2*(offset (probeBufferWire o (sectorProbe o base j).start)+sectorMedianOffset o base offset t j)+shift

noncomputable def sectorMesa (o : MesaOracle) (base : Nat) (offset : Nat → Rat) (shift : Rat)
    (i : GridAddress o.scale.intervals) (t : ProbeTriple) : Sample :=
  mergeProbeSample (o.gridSample i)
    (fun j => (probeSample o (sectorProbe o base j).start offset i).intercept)
    (sectorLeafOffset o base offset shift t) t.val (probeTriple_nonempty t.val t.property)

theorem sectorLeafOffset_bound (o : MesaOracle) (base : Nat) (offset : Nat → Rat) (shift noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) (shiftBound : |shift| ≤ 16*noise)
    (t : ProbeTriple) (j : Probe) (member : j ∈ t.val) :
    |sectorLeafOffset o base offset shift t j| ≤ 64*noise := by
  let x := offset (probeBufferWire o (sectorProbe o base j).start)
  let y := sectorMedianOffset o base offset t j
  have xb : |x| ≤ noise := bounded _
  have yb : |y| ≤ 22*noise := medianOffsets_abs_le offset (sectorProbeSchedule o base).2 t j noise bounded member
  have rho : 0 ≤ noise := (abs_nonneg _).trans xb
  have first := abs_add_le x y
  have full := abs_add_le (2*(x+y)) shift
  rw [abs_mul,abs_of_pos (by norm_num : (0 : Rat) < 2)] at full
  change |2*(x+y)+shift| ≤ _
  linarith only [first,full,xb,yb,shiftBound,rho]

theorem sectorMesa_accuracy (o : MesaOracle) (base : Nat) (offset : Nat → Rat) (shift noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) (shiftBound : |shift| ≤ 16*noise)
    (budget : 1024*((2^o.coefficientWidth.length : Nat) : Rat)*noise ≤ (meshSize o.scale.intervals)^2/65536)
    (i : GridAddress o.scale.intervals) (t : ProbeTriple) (face : Face) :
    |(sectorMesa o base offset shift i t).intercept face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤
      (meshSize o.scale.intervals)^2/8 := by
  have e := mergeProbeSample_intercept_bound (o.gridSample i)
    (fun j => (probeSample o (sectorProbe o base j).start offset i).intercept)
    (sectorLeafOffset o base offset shift t) t.val (probeTriple_nonempty t.val t.property)
    (o.scale.height (staircasePicture o.source) (gridPoint i)) ((meshSize o.scale.intervals)^2/8192) (64*noise)
    (fun j _ f => probeSample_intercept_bound o (sectorProbe o base j).start offset noise i f bounded budget)
    (fun j mem => sectorLeafOffset_bound o base offset shift noise bounded shiftBound t j mem) face
  change |(sectorMesa o base offset shift i t).intercept face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤ _
  change |(sectorMesa o base offset shift i t).intercept face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤ _ at e
  have cap : (1 : Rat) ≤ ((2^o.coefficientWidth.length : Nat) : Rat) := by
    exact_mod_cast Nat.two_pow_pos o.coefficientWidth.length
  have rho : 0 ≤ noise := (abs_nonneg _).trans (bounded base)
  have mul := mul_le_mul_of_nonneg_right cap rho
  nlinarith only [e,budget,mul,sq_nonneg (meshSize o.scale.intervals)]

theorem parityBlock_output_range (o : MesaOracle) (base : Nat) (v offset : Nat → Rat) (noise : Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length) (small : noise ≤ 1/1024)
    (bounded : ∀ j, |offset j| ≤ noise)
    (steps : GateEquations v offset base (parityBlock o (mesaOracleCircuit o) base).gates) :
    1/4-23*noise ≤ v (parityBlock o (mesaOracleCircuit o) base).output ∧
      v (parityBlock o (mesaOracleCircuit o) base).output ≤ 3/4+23*noise := by
  have ⟨_,_,probes,_,_⟩ := sectorProbe_steps o base v offset large positive steps
  have range (j : Probe) : 1/4-noise ≤ sectorProbeValue o base v j ∧
      sectorProbeValue o base v j ≤ 3/4+noise := by
    obtain ⟨jLarge,jSteps,value⟩ := probes j
    rw [value]
    exact probeValue_bounds o (sectorProbe o base j).start j.val v offset noise jLarge positive
      (by linarith only [small]) bounded jSteps
  rw [sectorValue_as_median o base v offset noise large positive small bounded steps]
  have b := probeMedian_bounded (sectorProbeValue o base v) (sectorMedianOffset o base offset)
    (1/4-noise) (3/4+noise) (22*noise) range
    (medianOffsets_abs_le offset (sectorProbeSchedule o base).2 · · noise bounded ·)
  exact ⟨by linarith only [b.1],by linarith only [b.2]⟩

theorem sectorValue_near (o : MesaOracle) (base : Nat) (v offset : Nat → Rat) (shift noise : Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length) (nonneg : 0 ≤ noise) (small : noise ≤ 1/1024)
    (bounded : ∀ j, |offset j| ≤ noise) (shiftBound : |shift| ≤ 16*noise)
    (decoder : 4096*(o.count : Rat)^2*noise ≤ 1)
    (inside : InBox (fun j => v j.val))
    (rails : v 4 = 1/2+offset 4 ∧ v 2 = 1/4+v 0/4+offset 2 ∧ v 3 = 1/4+v 1/4+offset 3)
    (steps : GateEquations v offset base (parityBlock o (mesaOracleCircuit o) base).gates)
    (i : GridAddress o.scale.intervals) (parity : addressedParity i = (o.xOdd,o.yOdd))
    (near : distanceLE (fun j => v j.val) (gridPoint i) (3*meshSize o.scale.intervals/4))
    (threshold : Rat) (lo : 1/3 ≤ threshold) (hi : threshold ≤ 2/3) :
    (sectorValue o base v shift ≤ threshold ↔ ∀ t : ProbeTriple,
        (sectorMesa o base offset shift i t).value (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat))
          (fun j => v j.val) ≤ threshold) ∧
    (threshold ≤ sectorValue o base v shift ↔ ∃ t : ProbeTriple,
        threshold ≤ (sectorMesa o base offset shift i t).value (meshSize o.scale.intervals)
          (12*(o.scale.intervals : Rat)) (fun j => v j.val)) := by
  let values := fun j => (probeSample o (sectorProbe o base j).start offset i).value (meshSize o.scale.intervals)
    (12*(o.scale.intervals : Rat)) (fun axis => v axis.val)
  let buffers := fun j => offset (probeBufferWire o (sectorProbe o base j).start)
  let shifts := sectorLeafOffset o base offset shift
  have ⟨_,_,probes,_,_⟩ := sectorProbe_steps o base v offset large positive steps
  have atCenter (j : Probe) : sectorProbeValue o base v j = 1/4+clip (values j)/2+buffers j := by
    obtain ⟨same,safe⟩ := probeCenter_near o (fun j => v j.val) inside i parity near j
    obtain ⟨earlier,laws,output⟩ := probes j
    rw [output]
    have h := probeValue_exact o (sectorProbe o base j).start j v offset noise earlier positive nonneg small
      decoder bounded inside rails safe laws
    dsimp only at h
    rwa [same] at h
  have outputEq : sectorValue o base v shift = probeMedian (fun j => clip (values j)) shifts := by
    unfold sectorValue
    rw [sectorValue_as_median o base v offset noise large positive small bounded steps,funext atCenter]
    exact unbuffer_probeMedian _ buffers (sectorMedianOffset o base offset) shift
  have thresh := clampedProbeMedian_threshold values shifts (64*noise) threshold
    (by linarith only [small,lo]) (by linarith only [small,hi])
    (sectorLeafOffset_bound o base offset shift noise bounded shiftBound)
  have merge := probeMedian_merge (o.gridSample i)
    (fun j => (probeSample o (sectorProbe o base j).start offset i).intercept)
    shifts (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) (fun j => v j.val)
  have replace : probeMedian values shifts = probeTriples.attach.sup' probeTriples_nonempty.attach
      (fun t => (sectorMesa o base offset shift i t).value (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat))
        (fun j => v j.val)) := merge
  dsimp only at thresh
  rw [outputEq]
  rw [replace,Finset.sup'_le_iff,Finset.le_sup'_iff] at thresh
  simpa only [Finset.mem_attach,forall_const,exists_prop,true_and] using thresh

theorem sectorValue_far (o : MesaOracle) (base : Nat) (v offset : Nat → Rat) (shift noise : Rat)
    (large : 4 < base) (positive : 0 < o.addressWidth.length) (nonneg : 0 ≤ noise) (small : noise ≤ 1/1024)
    (bounded : ∀ j, |offset j| ≤ noise) (shiftBound : |shift| ≤ 16*noise)
    (budget : 1024*((2^o.coefficientWidth.length : Nat) : Rat)*noise ≤ (meshSize o.scale.intervals)^2/65536)
    (decoder : 4096*(o.count : Rat)^2*noise ≤ 1)
    (inside : InBox (fun j => v j.val))
    (rails : v 4 = 1/2+offset 4 ∧ v 2 = 1/4+v 0/4+offset 2 ∧ v 3 = 1/4+v 1/4+offset 3)
    (steps : GateEquations v offset base (parityBlock o (mesaOracleCircuit o) base).gates)
    (far : ¬∃ i : GridAddress o.scale.intervals, addressedParity i = (o.xOdd,o.yOdd) ∧
      distanceLE (fun j => v j.val) (gridPoint i) (3*meshSize o.scale.intervals/4)) :
    sectorValue o base v shift < 1/3 := by
  let p : Point := fun j => v j.val
  let mesh := meshSize o.scale.intervals
  let steep := 12*(o.scale.intervals : Rat)
  have bounds := oracle_mesh_bounds o
  have n : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have steepPos : 0 < steep := by dsimp only [steep]; positivity
  have scale : 12 ≤ steep*mesh := by unfold steep mesh meshSize; field_simp; norm_num
  obtain ⟨good,count,reliable⟩ := reliableProbes_count o p inside
  have ⟨_,_,probes,_,_⟩ := sectorProbe_steps o base v offset large positive steps
  have reliableBound (j : Probe) (mem : j ∈ good) : sectorProbeValue o base v j ≤ 1/4+noise := by
    let i := o.probeCenter p inside j
    let sample := probeSample o (sectorProbe o base j).start offset i
    have outside : ¬distanceLE p (gridPoint i) (3*mesh/4) :=
      fun h => far ⟨i,probeCenter_parity o p inside j,h⟩
    have atGrid : sample.location = gridPoint i := gridSample_location o i
    have gridBox : InBox sample.location := by rw [atGrid]; exact gridPoint_in_box (mesaScale_intervals_pos o) i
    have deriv (axis : Fin 2) : |sample.gradient axis| ≤ 1/100 := gridSample_gradient_small o i axis
    have intercept (face : Face) : sample.intercept face ≤ 3/5 := by
      have centered := (abs_le.mp (oracle_height_small o (gridPoint i))).2
      have shifted := (abs_le.mp (probeSample_intercept_bound o (sectorProbe o base j).start offset noise i face bounded budget)).2
      have square : mesh^2 ≤ 1 := (pow_le_pow_left₀ bounds.1.le bounds.2 2).trans_eq (one_pow _)
      change sample.intercept face-o.scale.height (staircasePicture o.source) (gridPoint i) ≤ mesh^2/8192 at shifted
      linarith only [centered,shifted,square]
    have low := sample_below_of_far sample mesh steep p steepPos scale inside gridBox deriv intercept
      (by rwa [atGrid])
    obtain ⟨earlier,law,out⟩ := probes j
    have values := probeValue_exact o (sectorProbe o base j).start j v offset noise earlier positive nonneg small
      decoder bounded inside rails (reliable j mem) law
    rw [out]
    change v (probeBlock o (mesaOracleCircuit o).assembleNandNetlist j.val (sectorProbe o base j).start).output =
      1/4+clip (sample.value mesh steep p)/2+offset (probeBufferWire o (sectorProbe o base j).start) at values
    rw [values,show clip (sample.value mesh steep p) = 0 from max_eq_left ((min_le_right ..).trans low)]
    linarith only [(abs_le.mp (bounded (probeBufferWire o (sectorProbe o base j).start))).2]
  have medianBound := probeMedian_le_badThreshold (sectorProbeValue o base v) (sectorMedianOffset o base offset)
    (1/4+noise) (22*noise) good count reliableBound
    (fun t j mem => (abs_le.mp (medianOffsets_abs_le offset (sectorProbeSchedule o base).2 t j noise bounded mem)).2)
  unfold sectorValue
  rw [sectorValue_as_median o base v offset noise large positive small bounded steps]
  linarith only [medianBound,(abs_le.mp shiftBound).2,small]

end TFNP.QuadraticKKT.Backpropagation
