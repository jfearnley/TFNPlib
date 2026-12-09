import TFNP.Data.Circuit.RationalTrace.WeightedEvaluation
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.SampledCell
import TFNP.Reductions.LinearFixpointToEndOfLine.GridLabelsProgram

/-! # Compute Kuhn colors for continuous update circuits with checked weights -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit Kuhn LinearFixpoint PTime PTime.Encoding PTime.TM

abbrev WeightedColorInput := Circuit × Nat × List Nat
abbrev DisplacementLabelInput := Circuit × Nat × List Nat × List Rational

def weightedColorTraceInput (input : WeightedColorInput) : WeightedEvaluationInput :=
  let (c,mesh,weights) := input
  (c,samplePoint mesh (weights.map fun w => min mesh w))

def finishWeightedColor (input : WeightedColorInput × List Rational) : Nat :=
  let ((c,mesh,weights),trace) := input
  displacementLabel (c,mesh,weights,trace)

def weightedColor (input : WeightedColorInput) : Nat :=
  finishWeightedColor (input,evaluateWeighted (weightedColorTraceInput input))

private theorem coordinates_eq {n : Nat} (mesh : Nat) (point : Fin n → Int) :
    (gridWeightList point).map (fun w => min mesh w) = gridCoordinates mesh point := by
  simp only [gridWeightList,gridCoordinates,List.map_ofFn]
  rfl

theorem weightedColor_correct (x : Instance) (valid : x.valid = true) (point : Fin 3 → Int)
    (inDomain : InOrderedSimplex (displacementSide x.data) point) :
    weightedColor (x.data.update,displacementMesh x.data,gridWeightList point) =
      (gridColor x.data.update (displacementMesh x.data) point).val := by
  let c := x.data.update
  let m := displacementMesh x.data
  let coords := gridCoordinates m point
  let p := samplePoint m coords
  have facts := valid
  simp only [Instance.valid,Bool.and_eq_true] at facts
  have model := facts.1.1
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at model
  have width : p.length = c.inputs.length := by
    rw [model.1.1.1.1.1.2]
    simp [p,coords,gridCoordinates]
  have canonical (r : Rational) (h : r ∈ p) : r.valid = true :=
    List.all_eq_true.mp (samplePoint_valid ..) r h
  have evaluation := evaluateWeighted_eq c p x.updateWeights facts.2 width canonical
  have outputsPos (i : Fin 3) : 0 < (onOutput c (c.evaluate p) i.val).denominator := by
    let q := read (c.evaluate p) (c.outputs[i.val]?.getD 0)
    have v := clamp_valid (c.evaluated_read_valid p (c.outputs[i.val]?.getD 0))
    exact ((Rational.valid_iff (clamp q)).mp v).1
  unfold weightedColor weightedColorTraceInput finishWeightedColor
  dsimp only
  rw [coordinates_eq,evaluation]
  exact displacementLabel_eq_gridColor c m (displacementMesh_pos x.data) point inDomain _ outputsPos (fun _ => rfl)

abbrev WeightedCellInput := Circuit × Nat × GridKey

def weightedCellRow (input : WeightedCellInput × Nat) : WeightedColorInput :=
  let ((c,mesh,key),k) := input
  (c,mesh,vertexWeightsFor (c,key,k))

def weightedCellLabels (input : WeightedCellInput) : List Nat :=
  let (_,_,key) := input
  (List.range (key.origin.length+1)).map fun k => weightedColor (weightedCellRow (input,k))

theorem weightedCellRow_correct (x : Instance) (valid : x.valid = true)
    (cell : GridCell 3 (displacementSide x.data)) (k : Fin (cell.dimension+1)) :
    weightedColor (weightedCellRow ((x.data.update,displacementMesh x.data,cell.key),k.val)) =
      ((displacementFamily x.data).color cell.dimension cell.bound (cell.simplex.vertex k)).val := by
  let c := x.data.update
  let mesh := displacementMesh x.data
  let family := displacementFamily x.data
  let label := fun w => weightedColor (c,mesh,w)
  have facts := valid
  simp only [Instance.valid,InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at facts
  have cWidth : c.inputs.length = 3 := facts.1.1.1.1.1.1.1.2
  have top (point : Fin 3 → Int) (inDomain : InOrderedSimplex (displacementSide x.data) point) :
      label (gridWeightList point) = (family.color 3 (le_refl _) point).val := by
    rw [show family.color 3 (le_refl _) = _ from displacementFamily_top x.data]
    exact weightedColor_correct x valid point inDomain
  have padding : ((c.inputs.take (c.inputs.length-cell.key.origin.length)).map fun _ : Unit => (0 : Nat)) =
      List.replicate (3-cell.dimension) 0 := by
    change ((c.inputs.take (c.inputs.length-cell.key.origin.length)).map (Function.const Unit 0)) = _
    rw [List.map_const,List.length_take,Nat.min_eq_left (Nat.sub_le ..),cWidth,
      show cell.key.origin.length = cell.dimension from List.length_ofFn]
  change label (((c.inputs.take (c.inputs.length-cell.key.origin.length)).map fun _ => 0) ++
    keyVertexWeights (cell.key.origin,cell.key.order,k.val)) = _
  rw [padding,cell.keyVertexWeights_correct]
  exact evalPaddedColor family (displacementSide_pos x.data).le label top _ _ (Nat.add_sub_of_le cell.bound)
    _ ((cell.simplex.inChamber_iff _).mp cell.domain k)

theorem weightedCellLabels_correct (x : Instance) (valid : x.valid = true)
    (cell : GridCell 3 (displacementSide x.data)) :
    weightedCellLabels (x.data.update,displacementMesh x.data,cell.key) =
      List.ofFn fun i => (cell.simplex.labels ((displacementFamily x.data).color cell.dimension cell.bound) i).val := by
  apply List.ext_getElem
  · simp only [weightedCellLabels,List.length_map,List.length_range,List.length_ofFn,
      show cell.key.origin.length = cell.dimension from List.length_ofFn]
  · intro i a b
    simp only [weightedCellLabels,List.getElem_map,List.getElem_range,List.getElem_ofFn,Simplex.labels]
    exact weightedCellRow_correct x valid cell ⟨i,by simpa only [List.length_ofFn] using b⟩

ptime_encoding weightedColorInputEncoding : WeightedColorInput
ptime_encoding weightedColorFinishEncoding : WeightedColorInput × List Rational
ptime_encoding displacementLabelInputEncoding : DisplacementLabelInput
ptime_encoding weightedCellRowEncoding : WeightedCellInput × Nat

ptime_compile weightedColorTraceInput
ptime_compile finishWeightedColor
ptime_compile weightedCellRow

noncomputable def weightedColorCertificate :
    @Certificate WeightedColorInput (fun _ => Nat) weightedColorInputEncoding
      (fun _ => natBinaryEncoding) weightedColor := by
  let frame : PairInput weightedColorInputEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical weightedColorFinishEncoding (by
      intro args trace
      change constructor 0 (weightedColorInputEncoding.encode args ++
        (linearTraceOutputEncoding.encode trace ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let trace := evaluateWeightedCertificate.comp weightedColorTraceInput_tm_certificate
  let finish := frame.adapt finishWeightedColor_tm_certificate
  exact finish.comp (PairCertificate.pair (Certificate.identity weightedColorInputEncoding) trace)

end TFNP.ContinuousLocalOpt
