import TFNP.Reductions.ContinuousLocalOptToEndOfLine.WeightedColor

/-! # Evaluate the at most four vertices of a continuous grid cell -/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.TM PTime.Encoding Kuhn

structure ColorState where
  input : WeightedCellInput
  index : Nat
  reversed : List Nat
  deriving BinaryEncoding

def startColors (input : WeightedCellInput) : ColorState := ⟨input,0,[]⟩
def nextColorInput (state : ColorState) : WeightedColorInput :=
  weightedCellRow (state.input,state.index)
def addColor (input : ColorState × Nat) : ColorState :=
  let (state,label) := input
  ⟨state.input,state.index+1,label :: state.reversed⟩
def colorTick (state : ColorState) : ColorState :=
  addColor (state,weightedColor (nextColorInput state))
def finishColors (state : ColorState) : List Nat :=
  state.reversed.reverse.take (state.input.2.2.origin.length+1)

def weightedColorBatch (input : WeightedCellInput) : List Nat :=
  finishColors (colorTick (colorTick (colorTick (colorTick (startColors input)))))

private theorem short_range (n : Nat) (fits : n ≤ 4) : (List.range 4).take n = List.range n := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left fits]
  · simp

theorem weightedColorBatch_eq (input : WeightedCellInput) (fits : input.2.2.origin.length ≤ 3) :
    weightedColorBatch input = weightedCellLabels input := by
  change (((List.range 4).map (fun k => weightedColor (weightedCellRow (input,k)))).take
    (input.2.2.origin.length+1)) = _
  rw [← List.map_take,short_range _ (by omega : input.2.2.origin.length+1 ≤ 4)]
  rfl

ptime_encoding weightedCellInputEncoding : WeightedCellInput
ptime_encoding colorStateEncoding : ColorState
ptime_encoding colorStateFrameEncoding : ColorState × Nat
ptime_encoding weightedColorsEncoding : List Nat

ptime_compile startColors
ptime_compile nextColorInput
ptime_compile addColor
ptime_compile finishColors

private noncomputable def colorTickCertificate :
    @Certificate ColorState (fun _ => ColorState) colorStateEncoding (fun _ => colorStateEncoding) colorTick := by
  let frame : PairInput colorStateEncoding natBinaryEncoding :=
    PairInput.ofCanonical colorStateFrameEncoding (by
      intro state label
      change constructor 0 (colorStateEncoding.encode state ++ (natBinaryEncoding.encode label ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let label := weightedColorCertificate.comp nextColorInput_tm_certificate
  exact (frame.adapt addColor_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity colorStateEncoding) label)

noncomputable def weightedColorBatchCertificate :
    @Certificate WeightedCellInput (fun _ => List Nat) weightedCellInputEncoding
      (fun _ => weightedColorsEncoding) weightedColorBatch :=
  finishColors_tm_certificate.comp (colorTickCertificate.comp (colorTickCertificate.comp
    (colorTickCertificate.comp (colorTickCertificate.comp startColors_tm_certificate))))

end TFNP.ContinuousLocalOpt
