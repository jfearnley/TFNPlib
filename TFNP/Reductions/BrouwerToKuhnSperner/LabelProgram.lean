import TFNP.Reductions.BrouwerToKuhnSperner.Color
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface

/-! # Certified fixed-width queries for nonlinear displacement labels -/

namespace TFNP.Brouwer

open ContinuousLocalOpt Kuhn LinearFixpoint PTime PTime.Encoding PTime.TM

def gridShape (x : Instance) : KuhnSperner.Instance :=
  ⟨x.circuit.inputs, x.gridSide, ⟨[], [], []⟩⟩

def labelAxes (x : Instance) : List Unit := x.circuit.inputs.flatMap (fun _ => (gridShape x).slots)

def labelOutputAxes (x : Instance) : List Unit := () :: x.circuit.inputs

abbrev LabelInput := Instance × Bits

def prepareLabel (input : LabelInput) : WeightedColorInput :=
  let (x, wires) := input
  gridColorInput (x, readSlots ((gridShape x).slots, x.circuit.inputs, wires))

def finishLabel (input : LabelInput × Nat) : Bits :=
  writeSlot (labelOutputAxes input.1.1, input.2)

def runLabel (input : LabelInput) : Bits := finishLabel (input, weightedColor (prepareLabel input))

theorem labelAxes_length (x : Instance) : (labelAxes x).length = x.circuit.inputs.length * (gridShape x).slots.length := by
  have h (xs ys : List Unit) : (xs.flatMap (fun _ => ys)).length = xs.length*ys.length := by
    induction xs with
    | nil => simp
    | cons _ tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  exact h ..

theorem runLabel_length (x : Instance) (w : Bits) : (runLabel (x,w)).length = (labelOutputAxes x).length := by
  unfold runLabel finishLabel
  dsimp only
  rw [writeSlot_eq, encodeSlot_length]

theorem labelQuery_correct (x : Instance) (valid : x.valid = true)
    (p : Fin x.circuit.inputs.length → Int) (domain : InOrderedSimplex x.gridSide p) :
    let wires := writeSlots ((gridShape x).slots, KuhnSperner.pointWeights p)
    readSlot (runLabel (x,wires)) = (gridColor x.circuit x.mesh p).val := by
  let coordinates := KuhnSperner.pointWeights p
  let slots := (gridShape x).slots
  have dimensions : coordinates.length = x.circuit.inputs.length := List.length_ofFn ..
  have fits (v : Nat) (h : v ∈ coordinates) : v < 2^slots.length := by
    have mass := KuhnSperner.pointWeights_sum x.gridSide p domain
    have sumBound : coordinates.sum ≤ x.gridSide := by
      have upper := domain.upper
      cases n : x.circuit.inputs.length with
      | zero =>
        have empty : coordinates = [] := List.length_eq_zero_iff.mp (dimensions.trans n)
        rw [empty]
        simp
      | succ k =>
        let j : Fin x.circuit.inputs.length := ⟨k, by omega⟩
        have weightEq : ∑ i, weight p i = p j := by
          rw [weight_sum]
          exact (congrArg (prefixCoordinate p) n).trans (prefixCoordinate_succ p j.isLt)
        rw [weightEq] at mass
        have h : (coordinates.sum : Int) ≤ x.gridSide := mass.trans_le (upper j)
        exact_mod_cast h
    exact ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ h).trans sumBound).trans_lt (gridShape x).side_fits
  have decoded : readSlots (slots, x.circuit.inputs, writeSlots (slots,coordinates)) = coordinates := by
    rw [readSlots_eq, writeSlots_eq, ← dimensions, decodeSlots_encodeSlots _ _ fits]
  have computed := gridColor_correct x valid p domain
  change readSlot (writeSlot (labelOutputAxes x, weightedColor (prepareLabel (x,writeSlots (slots,coordinates))))) = _
  have prepared : prepareLabel (x,writeSlots (slots,coordinates)) = gridColorInput (x,coordinates) := by
    unfold prepareLabel
    dsimp only
    rw [decoded]
  rw [prepared, computed, readSlot_eq, writeSlot_eq, decodeSlot_encodeSlot]
  unfold labelOutputAxes
  have bound := (gridColor x.circuit x.mesh p).isLt
  exact bound.trans_le Nat.lt_two_pow_self.le

ptime_encoding labelInputEncoding : LabelInput
ptime_encoding labelFinishEncoding : LabelInput × Nat

ptime_compile labelAxes
ptime_compile labelOutputAxes
ptime_compile prepareLabel
ptime_compile finishLabel

private noncomputable def runLabelCertificate :
    @Certificate LabelInput (fun _ => Bits) labelInputEncoding (fun _ => gridTransitionOutputEncoding) runLabel := by
  let frame : PairInput labelInputEncoding natBinaryEncoding :=
    PairInput.ofCanonical labelFinishEncoding (by
      intro input label
      change constructor 0 (labelInputEncoding.encode input ++ (encodeNat label ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl)
  let label := weightedColorCertificate.comp prepareLabel_tm_certificate
  exact (frame.adapt finishLabel_tm_certificate).comp (PairCertificate.pair (Certificate.identity labelInputEncoding) label)

noncomputable def rawLabelCertificate :
    @Certificate LabelInput (fun _ => Bits) labelInputEncoding (fun _ => Raw.encoding) runLabel :=
  (Raw.deserializeBoolList gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees).comp runLabelCertificate

end TFNP.Brouwer
