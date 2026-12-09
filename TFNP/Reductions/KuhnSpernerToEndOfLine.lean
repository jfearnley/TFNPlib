import TFNP.Reductions.KuhnSpernerToEndOfLine.Synthesis

/-!
# KuhnSperner reduces to EndOfLine

The target circuits follow oriented facets of the succinct triangulation.
An endpoint away from the designated source yields a full-dimensional
simplex whose labels cover every color.

## References

Kuhn, [Simplicial approximation of fixed points](https://pmc.ncbi.nlm.nih.gov/articles/PMC225246/).
-/

namespace TFNP.KuhnSperner

open Kuhn PTime.Encoding

private theorem valid_grid (x : Instance) (valid : x.valid = true) : 0 < x.axes.length ∧ 0 < x.side := by
  simp only [Instance.valid, Bool.and_eq_true_iff, Bool.not_eq_true', decide_eq_true_eq] at valid
  refine ⟨?_, valid.1.1.2⟩
  by_contra h
  exact Bool.false_ne_true (valid.1.1.1 ▸ List.isEmpty_iff_length_eq_zero.mpr (by omega))

private theorem transitions_at_start (x : Instance) (valid : x.valid = true) :
    let zero := List.replicate (wireWidth x) false
    transition (x, false, zero) = zero ∧ transition (x, true, zero) ≠ zero ∧
      transition (x, false, transition (x, true, zero)) = zero := by
  obtain ⟨positiveDim, positive⟩ := valid_grid x valid
  let family := x.colorFamily positive
  have sidePositive : (0 : Int) < x.side := by omega
  have fits : (x.side : Int) ≤ 2^x.slots.length := by exact_mod_cast x.side_fits.le
  have start := stepGridBits_start family sidePositive x.slots.length x.axes_fits fits positiveDim
  have back : stepGridBits family sidePositive x.slots.length
      (stepGridBits family sidePositive x.slots.length (List.replicate (wireWidth x) false) true) false =
      List.replicate (wireWidth x) false := by
    let source := GridCell.start x.axes.length x.side
    rw [show List.replicate (wireWidth x) false = source.bits x.slots.length from (GridCell.start_bits ..).symm]
    rw [source.step_bits family sidePositive x.slots.length x.axes_fits fits,
      GridCell.step_bits family sidePositive x.slots.length x.axes_fits fits]
    exact congrArg (GridCell.bits x.slots.length)
      (source.step_back_of_port family sidePositive true .up (GridCell.start_outgoing family positiveDim))
  dsimp only
  simp only [transition_correct x positive]
  exact ⟨start.1, start.2, back⟩

private theorem line_valid (x : Instance) (valid : x.valid = true) : (lineInstance x).valid = true := by
  have positive := (valid_grid x valid).2
  let zero := List.replicate (wireWidth x) false
  have width : zero.length = wireWidth x := List.length_replicate ..
  obtain ⟨nextValid, nextIn, nextOut, nextEval⟩ := lineCircuit_correct x positive true zero width
  obtain ⟨prevValid, prevIn, prevOut, prevEval⟩ := lineCircuit_correct x positive false zero width
  have origin : (lineInstance x).zero = zero := by
    change (lineInstance x).successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const]
    exact congrArg (fun n => List.replicate n false) nextIn
  have start := transitions_at_start x valid
  simp only [EndOfLine.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true_iff, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne]
  refine ⟨⟨⟨⟨⟨nextValid, nextIn.trans nextOut.symm⟩, ⟨prevValid, prevIn.trans prevOut.symm⟩⟩,
    nextIn.trans prevIn.symm⟩, ?_⟩, ?_⟩
  · rw [origin]
    exact prevEval.trans start.1
  · rw [origin]
    exact fun same => start.2.1 (nextEval.symm.trans same)

private theorem solutionCell (x : Instance) (valid : x.valid = true) (w : Bits)
    (accepted : EndOfLine.IsSolution (lineInstance x) (.vertex w)) :
    ∃ cell : GridCell x.axes.length x.side,
      decodeGridBits x.axes.length x.side x.slots.length w = some cell ∧ cell.dimension = x.axes.length ∧
      (cell.simplex.labels ((x.colorFamily (valid_grid x valid).2).color cell.dimension cell.bound)).Panchromatic := by
  let y := lineInstance x
  let zero := List.replicate (wireWidth x) false
  have positive := (valid_grid x valid).2
  have sidePositive : (0 : Int) < x.side := by omega
  let family := x.colorFamily positive
  have targetWidth : y.successor.inputWidth = wireWidth x :=
    (lineCircuit_correct x positive true zero (List.length_replicate ..)).2.1
  have origin : y.zero = zero := by
    change y.successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const]
    exact congrArg (fun n => List.replicate n false) targetWidth
  simp only [EndOfLine.IsSolution, EndOfLine.check, Bool.and_eq_true_iff, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at accepted
  have width : w.length = wireWidth x := accepted.1.2.trans targetWidth
  have next (v : Bits) (h : v.length = wireWidth x) : y.successor.eval v = transition (x, true, v) :=
    (lineCircuit_correct x positive true v h).2.2.2
  have prev (v : Bits) (h : v.length = wireWidth x) : y.predecessor.eval v = transition (x, false, v) :=
    (lineCircuit_correct x positive false v h).2.2.2
  have sameWidth (outgoing : Bool) : (transition (x, outgoing, w)).length = wireWidth x := by
    rw [transition_correct x positive, stepGridBits_length, width]
  have endpoint (outgoing : Bool) (away : w ≠ zero)
      (breaks : transition (x, !outgoing, transition (x, outgoing, w)) ≠ w) :
      ∃ cell : GridCell x.axes.length x.side,
        decodeGridBits x.axes.length x.side x.slots.length w = some cell ∧ cell.dimension = x.axes.length ∧
        (cell.simplex.labels (family.color cell.dimension cell.bound)).Panchromatic := by
    have geometric := breaks
    rw [transition_correct x positive, transition_correct x positive] at geometric
    obtain ⟨cell, decoded, other, failed⟩ := stepGridBits_break family sidePositive x.slots.length
      x.axes_fits (by exact_mod_cast x.side_fits.le) w outgoing away geometric
    exact ⟨cell, decoded, cell.break_is_full family sidePositive outgoing other failed⟩
  rcases accepted.2 with back | ⟨other, forward⟩
  · change y.predecessor.eval (y.successor.eval w) ≠ w at back
    rw [next w width, prev _ (sameWidth true)] at back
    apply endpoint true _ back
    intro same
    exact back (same ▸ (transitions_at_start x valid).2.2)
  · change w ≠ y.zero at other
    change y.successor.eval (y.predecessor.eval w) ≠ w at forward
    rw [prev w width, next _ (sameWidth false)] at forward
    exact endpoint false (fun same => other (same.trans origin.symm)) forward

def recover (input : Instance × EndOfLine.Answer) : Answer :=
  let (x, answer) := input
  if !x.valid then .invalidInstance
  else match answer with
    | .invalidInstance => .invalidInstance
    | .vertex w => .panchromatic (unpackKey (x.axes, x.slots, w))

private theorem recover_correct (x : Instance) (a : EndOfLine.Answer)
    (accepted : EndOfLine.IsSolution (lineInstance x) a) : IsSolution x (recover (x, a)) := by
  cases valid : x.valid with
  | false => simp [recover, IsSolution, check, valid]
  | true =>
    cases a with
    | invalidInstance => simp [EndOfLine.IsSolution, EndOfLine.check, line_valid x valid] at accepted
    | vertex w =>
      obtain ⟨cell, decoded, full, colors⟩ := solutionCell x valid w accepted
      have key : unpackKey (x.axes, x.slots, w) = cell.key := by
        unfold decodeGridBits at decoded
        dsimp only at decoded
        rw [unpackKey_eq]
        split at decoded
        · contradiction
        · rename_i seen found
          split at decoded
          · obtain rfl := Option.some.inj decoded
            exact (GridKey.key_of_decode _ _ found).symm
          · contradiction
      simpa only [recover, valid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, key] using
        panchromatic_solution x valid (valid_grid x valid).2 cell full colors

ptime_encoding recoveryEncoding : Instance × EndOfLine.Answer
ptime_compile_compact recover

private def recoveryFrame : PairInput Instance.binaryEncoding EndOfLine.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (EndOfLine.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

noncomputable def toEndOfLine : Reduction problem EndOfLine.problem :=
  Reduction.ofCompiled lineInstance recover ⟨lineInstanceCertificate⟩ recoveryFrame ⟨recover_tm_certificate⟩ recover_correct

end TFNP.KuhnSperner

namespace TFNP

noncomputable abbrev kuhnSpernerToEndOfLineReduction := KuhnSperner.toEndOfLine

end TFNP
