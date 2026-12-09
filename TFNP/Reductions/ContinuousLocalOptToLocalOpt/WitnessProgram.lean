import TFNP.Reductions.ContinuousLocalOptToLocalOpt.LocalPrograms

/-! # A certified rounded continuous witness from the supplied local optimum -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit PTime PTime.Encoding PTime.TM

abbrev LocalWitnessInput := Instance × LocalOpt.Answer

structure WitnessStart where
  valid : Bool
  data : InstanceData
  point : RationalPoint
  deriving BinaryEncoding

structure WitnessTraceState where
  start : WitnessStart
  update : List Rational
  nextPoint : RationalPoint
  roundedPoint : RationalPoint
  pending : List RationalPoint
  potentials : List (List Rational)
  deriving BinaryEncoding

def witnessBits (answer : LocalOpt.Answer) : Bits :=
  match answer with
  | .invalidInstance => []
  | .vertex v => v

def startWitness (arg : LocalWitnessInput) : WitnessStart :=
  ⟨arg.1.valid,arg.1.data,pointOnDiscreteMesh (arg.1.data,witnessBits arg.2)⟩

def witnessUpdateInput (arg : WitnessStart) : WeightedEvaluationInput :=
  (arg.data.update,arg.point.coordinates)

def prepareWitnessTraces (arg : WitnessStart × List Rational) : WitnessTraceState :=
  let (start,vals) := arg
  let next := start.data.updateAt vals
  let rounded := pointOnDiscreteMesh (start.data,roundPointBits (start.data,next))
  ⟨start,vals,next,rounded,[start.point,next,rounded],[]⟩

def witnessPotentialInput (state : WitnessTraceState) : WeightedEvaluationInput :=
  let p := state.pending.headD state.start.point
  (state.start.data.potential,p.coordinates)

def recordWitnessPotential (input : WitnessTraceState × List Rational) : WitnessTraceState :=
  let (state,values) := input
  { state with pending := state.pending.tail, potentials := values :: state.potentials }

def witnessPotentialTick (state : WitnessTraceState) : WitnessTraceState :=
  recordWitnessPotential (state,evaluateWeighted (witnessPotentialInput state))

def completeWitness (state : WitnessTraceState) : Answer :=
  let d := state.start.data
  if !state.start.valid then .invalidInstance
  else
    let rounded := state.potentials[0]?.getD []
    let updated := state.potentials[1]?.getD []
    let original := state.potentials[2]?.getD []
    if ((d.potentialAt original).subRaw d.epsilon).le (d.potentialAt updated) then
      .optimum state.start.point original state.update updated
    else .potentialViolation state.roundedPoint state.nextPoint rounded updated

def localWitnessProgram (arg : LocalWitnessInput) : Answer :=
  let start := startWitness arg
  let update := evaluateWeighted (witnessUpdateInput start)
  let traces := prepareWitnessTraces (start,update)
  completeWitness (witnessPotentialTick (witnessPotentialTick (witnessPotentialTick traces)))

theorem localWitnessProgram_invalid (x : Instance) (invalid : x.valid = false) (a : LocalOpt.Answer) :
    localWitnessProgram (x,a) = .invalidInstance := by
  unfold localWitnessProgram completeWitness
  change (if !x.valid then _ else _) = _
  simp [invalid]

theorem localWitnessProgram_eq (x : Instance) (valid : x.valid = true) (a : LocalOpt.Answer) :
    localWitnessProgram (x,a) = roundedAnswer (x,witnessBits a) := by
  let start := startWitness (x,a)
  let p := start.point
  let q := updateValue x.data p
  let r := pointOnDiscreteMesh (x.data,roundPointBits (x.data,q))
  have syntaxOK := valid
  simp only [Instance.valid,Bool.and_eq_true] at syntaxOK
  have shape := syntaxOK.1.1
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at shape
  have traceUpdate : evaluateWeighted (witnessUpdateInput start) = x.data.update.evaluate p.coordinates :=
    evaluateWeighted_eq x.data.update p.coordinates x.updateWeights syntaxOK.2
      shape.1.1.1.1.1.2.symm (p.coord_valid (pointOnDiscreteMesh_inCube _ _))
  have tracePotential (t : RationalPoint) (cube : t.inCube = true) :
      evaluateWeighted (x.data.potential,t.coordinates) = x.data.potential.evaluate t.coordinates :=
    evaluateWeighted_eq x.data.potential t.coordinates x.potentialWeights syntaxOK.1.2
      shape.1.1.1.1.1.1.1.2.symm (t.coord_valid cube)
  have pe := tracePotential p (pointOnDiscreteMesh_inCube _ _)
  have qe := tracePotential q (updateCube _ _)
  have re := tracePotential r (pointOnDiscreteMesh_inCube _ _)
  let base := prepareWitnessTraces (start,x.data.update.evaluate p.coordinates)
  let tick1 := recordWitnessPotential (base,x.data.potential.evaluate p.coordinates)
  let tick2 := recordWitnessPotential (tick1,x.data.potential.evaluate q.coordinates)
  let tick3 := recordWitnessPotential (tick2,x.data.potential.evaluate r.coordinates)
  have one : witnessPotentialTick base = tick1 := by
    change recordWitnessPotential (base,evaluateWeighted (x.data.potential,p.coordinates)) = _
    rw [pe]
  have two : witnessPotentialTick tick1 = tick2 := by
    change recordWitnessPotential (tick1,evaluateWeighted (x.data.potential,q.coordinates)) = _
    rw [qe]
  have three : witnessPotentialTick tick2 = tick3 := by
    change recordWitnessPotential (tick2,evaluateWeighted (x.data.potential,r.coordinates)) = _
    rw [re]
  change completeWitness (witnessPotentialTick (witnessPotentialTick (witnessPotentialTick
    (prepareWitnessTraces (start,evaluateWeighted (witnessUpdateInput start)))))) = _
  rw [traceUpdate,show prepareWitnessTraces (start,x.data.update.evaluate p.coordinates) = base from rfl,one,two,three]
  rfl

ptime_encoding localWitnessInputEncoding : LocalWitnessInput
ptime_encoding witnessStartEncoding : WitnessStart
ptime_encoding witnessTraceStateEncoding : WitnessTraceState
ptime_encoding witnessInitialFrameEncoding : WitnessStart × List Rational
ptime_encoding witnessPotentialFrameEncoding : WitnessTraceState × List Rational

ptime_compile startWitness
ptime_compile witnessUpdateInput
ptime_compile prepareWitnessTraces
ptime_compile witnessPotentialInput
ptime_compile recordWitnessPotential
ptime_compile completeWitness

open LinearFixpoint (linearTraceOutputEncoding)

private noncomputable def witnessInitCertificate :
    @Certificate WitnessStart (fun _ => WitnessTraceState) witnessStartEncoding
      (fun _ => witnessTraceStateEncoding)
      (fun start => prepareWitnessTraces (start,evaluateWeighted (witnessUpdateInput start))) := by
  let frame : PairInput witnessStartEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical witnessInitialFrameEncoding (by
      intro start vals
      change constructor 0 (witnessStartEncoding.encode start ++ (linearTraceOutputEncoding.encode vals ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let values := evaluateWeightedCertificate.comp witnessUpdateInput_tm_certificate
  exact (frame.adapt prepareWitnessTraces_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity witnessStartEncoding) values)

private noncomputable def witnessTickCertificate :
    @Certificate WitnessTraceState (fun _ => WitnessTraceState) witnessTraceStateEncoding
      (fun _ => witnessTraceStateEncoding) witnessPotentialTick := by
  let frame : PairInput witnessTraceStateEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical witnessPotentialFrameEncoding (by
      intro state vals
      change constructor 0 (witnessTraceStateEncoding.encode state ++ (linearTraceOutputEncoding.encode vals ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let values := evaluateWeightedCertificate.comp witnessPotentialInput_tm_certificate
  exact (frame.adapt recordWitnessPotential_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity witnessTraceStateEncoding) values)

noncomputable def localWitnessProgramCertificate :
    @Certificate LocalWitnessInput (fun _ => Answer) localWitnessInputEncoding
      (fun _ => AnswerData.binaryEncoding) localWitnessProgram :=
  completeWitness_tm_certificate.comp (witnessTickCertificate.comp (witnessTickCertificate.comp
    (witnessTickCertificate.comp (witnessInitCertificate.comp startWitness_tm_certificate))))

end TFNP.ContinuousLocalOpt
