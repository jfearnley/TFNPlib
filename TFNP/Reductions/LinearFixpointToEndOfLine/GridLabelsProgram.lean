import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyMoves
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledGridColor

/-!
# Grid-cell labels through fixed-width inputs

A lower-dimensional cell shares the top coloring after prepending
zero weights. Its vertex list uses the same circuit evaluation at each
vertex, with room for the top dimension in every sample.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit Kuhn

def gridWeightList {n : Nat} (point : Fin n → Int) : List Nat :=
  List.ofFn fun i => (Kuhn.weight point i).toNat

private theorem gridWeightList_prependZero {n : Nat} (point : Fin n → Int) :
    gridWeightList (prependZero point) = 0 :: gridWeightList point := by
  rw [gridWeightList, List.ofFn_succ]
  simp only [weight_prependZero_zero, Int.toNat_zero, weight_prependZero_succ, gridWeightList]

theorem evalPaddedColor {height : Nat} {side : Int} (family : ColorFamily height side)
    (sideNonnegative : 0 ≤ side) (label : List Nat → Nat)
    (top : ∀ point, InOrderedSimplex side point →
      label (gridWeightList point) = (family.color height (le_refl _) point).val)
    (padding n : Nat) (reaches : n+padding = height) (point : Fin n → Int)
    (within : InOrderedSimplex side point) :
    label (List.replicate padding 0 ++ gridWeightList point) =
      (family.color n (by omega) point).val := by
  induction padding generalizing n with
  | zero =>
    have eq : n = height := by omega
    subst n
    exact top _ within
  | succ padding ih =>
    have domain := prependZero_inOrderedSimplex sideNonnegative within
    have lifted := ih (n+1) (by omega) (prependZero point) domain
    rw [gridWeightList_prependZero] at lifted
    have appendZero : List.replicate padding (0 : Nat) ++ 0 :: gridWeightList point =
        List.replicate (padding+1) 0 ++ gridWeightList point := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [appendZero] at lifted
    rw [family.compatible n (by omega) point within] at lifted
    exact lifted

def vertexWeightsFor (input : Circuit × GridKey × Nat) : List Nat :=
  let (c,key,k) := input
  let pad := ((c.inputs.take (c.inputs.length-key.origin.length)).map fun _ => 0)
  pad ++ keyVertexWeights (key.origin,key.order,k)

theorem vertexWeightsFor_length (c : Circuit) (key : GridKey) (k : Nat)
    (bound : key.origin.length ≤ c.inputs.length) :
    (vertexWeightsFor (c,key,k)).length = c.inputs.length := by
  simp only [vertexWeightsFor, List.length_append, List.length_map, List.length_take,
    Nat.min_eq_left (Nat.sub_le ..), keyVertexWeights_length, Nat.sub_add_cancel bound]

private def cellLabelInput (input : Circuit × Nat × Nat × Nat × GridKey × Nat) :
    Circuit × Nat × Nat × Nat × List Nat :=
  let (c,mesh,den,modulus,key,k) := input
  (c,mesh,den,modulus,vertexWeightsFor (c,key,k))

def cellLabel (input : Circuit × Nat × Nat × Nat × GridKey × Nat) : Nat :=
  gridColorWithScale (cellLabelInput input)

def cellLabels (input : Circuit × Nat × Nat × Nat × GridKey) : List Nat :=
  let (c,mesh,den,modulus,key) := input
  (List.range (key.origin.length+1)).map fun k => cellLabel (c,mesh,den,modulus,key,k)

theorem cellLabel_correct (c : Circuit) (positiveDim : 0 < c.inputs.length)
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (cell : GridCell c.inputs.length (gridSide c)) (k : Fin (cell.dimension+1)) :
    cellLabel (c,gridMesh c,traceScale c (gridMesh c),traceModulus c (gridMesh c),cell.key,k.val) =
      ((gridColorFamily c positiveDim).color cell.dimension cell.bound (cell.simplex.vertex k)).val := by
  let mesh := gridMesh c
  let den := traceScale c mesh
  let modulus := traceModulus c mesh
  let label := fun weights => gridColorWithScale (c,mesh,den,modulus,weights)
  let family := gridColorFamily c positiveDim
  have top (point : Fin c.inputs.length → Int) (within : InOrderedSimplex (gridSide c) point) :
      label (gridWeightList point) = (family.color c.inputs.length (le_refl _) point).val := by
    change gridColorWithScale (c,mesh,den,modulus,gridWeightList point) =
      (family.color c.inputs.length (le_refl _) point).val
    rw [show family.color c.inputs.length (le_refl _) = gridColor c mesh from
      ColorFamily.fromColor_top ..]
    exact gridColorWithScale_correct c valid linear rfl mesh (gridMesh_positive c) point within
  have padding : ((c.inputs.take (c.inputs.length-cell.key.origin.length)).map fun _ : Unit => (0 : Nat)) =
      List.replicate (c.inputs.length-cell.dimension) 0 := by
    change ((c.inputs.take (c.inputs.length-cell.key.origin.length)).map (Function.const Unit 0)) = _
    rw [List.map_const, List.length_take, show cell.key.origin.length = cell.dimension from List.length_ofFn]
    simp only [Nat.min_eq_left (Nat.sub_le ..)]
  change label (((c.inputs.take (c.inputs.length-cell.key.origin.length)).map fun _ => 0) ++
    keyVertexWeights (cell.key.origin,cell.key.order,k.val)) = _
  rw [padding, cell.keyVertexWeights_correct]
  apply evalPaddedColor family (by unfold gridSide; positivity) label top
  · exact Nat.add_sub_of_le cell.bound
  · exact (cell.simplex.inChamber_iff (gridSide c)).mp cell.domain k

theorem cellLabels_correct (c : Circuit) (positiveDim : 0 < c.inputs.length)
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (cell : GridCell c.inputs.length (gridSide c)) :
    cellLabels (c,gridMesh c,traceScale c (gridMesh c),traceModulus c (gridMesh c),cell.key) =
      List.ofFn (fun i => (cell.simplex.labels ((gridColorFamily c positiveDim).color cell.dimension cell.bound) i).val) := by
  apply List.ext_getElem
  · simp only [cellLabels, List.length_map, List.length_range, List.length_ofFn, show cell.key.origin.length = cell.dimension from List.length_ofFn]
  · intro i a b
    simp only [cellLabels, List.getElem_map,List.getElem_range,List.getElem_ofFn, Simplex.labels]
    exact cellLabel_correct c positiveDim valid linear cell ⟨i,by simpa only [List.length_ofFn] using b⟩

open PTime PTime.Encoding PTime.TM

ptime_encoding cellLabelInputEncoding : Circuit × Nat × Nat × Nat × GridKey × Nat
ptime_compile cellLabelInput

noncomputable def cellLabelCertificate :
    @Certificate (Circuit × Nat × Nat × Nat × GridKey × Nat) (fun _ => Nat)
      cellLabelInputEncoding (fun _ => natBinaryEncoding) cellLabel :=
  gridColorWithScaleCertificate.comp cellLabelInput_tm_certificate

end TFNP.LinearFixpoint
