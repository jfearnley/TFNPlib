import TFNP.Data.Circuit.Comparison
import TFNP.Data.Circuit.Conditional
import TFNP.Reductions.SinkOfDagToLocalOpt.Correctness

/-! # Circuit realization of the witnessed sink search -/

namespace TFNP.SinkOfDagToLocalOpt

open BooleanCircuit

private def tests (x : SinkOfDag.Instance) : BooleanCircuit :=
  x.potential.compareOutputs (x.successor.plug x.potential)

private def keepGoing (x : SinkOfDag.Instance) : BooleanCircuit :=
  choose (x.successor.plug (tests x)) x.successor (identityFor x.successor.inputs)

def build (x : SinkOfDag.Instance) : LocalOpt.Instance :=
  let active := tests x
  let complemented := active.emitNots active.outputs
  let potential := x.potential.emitNots x.potential.outputs
  ⟨choose active (keepGoing x) (zeroFor x.successor.inputs), complemented.parallel potential⟩

private theorem widths (x : SinkOfDag.Instance) (valid : x.valid = true) :
    x.successor.valid = true ∧ x.potential.valid = true ∧
      x.successor.outputWidth = x.successor.inputWidth ∧
      x.successor.inputWidth = x.potential.inputWidth := by
  simp only [SinkOfDag.Instance.valid, validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact ⟨valid.1.1.1, valid.1.2, valid.1.1.2.symm, valid.2⟩

private theorem tester_input (x : SinkOfDag.Instance) :
    (tests x).inputWidth = x.potential.inputWidth := compareOutputs_input _ _

private theorem tester (x : SinkOfDag.Instance) (valid : x.valid = true) (v : Bits)
    (len : v.length = x.successor.inputWidth) :
    (tests x).valid = true ∧ (tests x).eval v = [x.hasEdge v] := by
  obtain ⟨s, p, sw, eq⟩ := widths x valid
  have width := sw.trans eq
  have nested := valid_plug _ _ s p width
  obtain ⟨flag, out⟩ := compareOutputs_correct x.potential (x.successor.plug x.potential) v
    p nested eq.symm (len.trans eq) (by simp [plug, outputWidth])
  refine ⟨flag, ?_⟩
  rw [tests, out, eval_plug _ _ _ s p width]
  rfl

theorem build_layout (x : SinkOfDag.Instance) (valid : x.valid = true) : Layout x (build x) := by
  obtain ⟨s, p, sw, eq⟩ := widths x valid
  let active := tests x
  let follow := keepGoing x
  let stopped := zeroFor x.successor.inputs
  let ident := identityFor x.successor.inputs
  let further := x.successor.plug active
  let a := active.emitNots active.outputs
  let b := x.potential.emitNots x.potential.outputs
  have activeWidth : active.inputWidth = x.successor.inputWidth := (tester_input x).trans eq.symm
  have activeValid : active.valid = true := (tester x valid x.start x.successor.zero_length).1
  have furtherValid : further.valid = true :=
    valid_plug _ _ s activeValid (sw.trans activeWidth.symm)
  have followOn (v : Bits) (len : v.length = x.successor.inputWidth) :
      follow.valid = true ∧ follow.inputWidth = x.successor.inputWidth ∧
      follow.outputWidth = x.successor.outputWidth ∧
      follow.eval v = if x.hasEdge (x.successor.eval v) then x.successor.eval v else v := by
    have stepLen := x.successor_length valid v
    have seen : further.eval v = [x.hasEdge (x.successor.eval v)] := by
      rw [show further = x.successor.plug active from rfl,
        eval_plug _ _ _ s activeValid (sw.trans activeWidth.symm)]
      exact (tester x valid _ stepLen).2
    have identWidth : ident.outputWidth = x.successor.inputWidth := by
      simp [ident, identityFor, outputWidth, inputWidth]
    obtain ⟨h, w, out, semantics⟩ := choose_correct further x.successor ident v _ furtherValid s
      (identityFor_valid _) rfl rfl len (sw.trans identWidth.symm) seen
    refine ⟨h, w, out, ?_⟩
    change (further.choose x.successor ident).eval v = _
    rw [semantics, show ident.eval v = v from identityFor_eval _ _ len]
  have nextOn (v : Bits) (len : v.length = x.successor.inputWidth) :
      (build x).next.validSelfMap = true ∧ (build x).next.inputWidth = x.successor.inputWidth ∧
        (build x).next.eval v = next x v := by
    obtain ⟨f, fw, ow, values⟩ := followOn v len
    have sameWidth : follow.outputWidth = stopped.outputWidth := by rw [ow, sw, zeroFor_width]; rfl
    have vlen := len.trans activeWidth.symm
    obtain ⟨h, w, output, ev⟩ := choose_correct active follow stopped v (x.hasEdge v)
      activeValid f (zeroFor_valid _) (activeWidth.trans fw.symm) activeWidth vlen sameWidth (tester x valid v len).2
    have ww := w.trans activeWidth
    have out := output.trans (ow.trans sw)
    refine ⟨?_, ww, ?_⟩
    · change ((choose active follow stopped).valid &&
        (choose active follow stopped).inputWidth == (choose active follow stopped).outputWidth) = true
      simp [h, ww, out]
    · change (choose active follow stopped).eval v = next x v
      rw [ev, values, show stopped.eval v = x.start from zeroFor_eval _ _]
      rfl
  have outValid : a.valid = true := emitNots_valid _ _ activeValid (pins_bounded _ activeValid)
  have potValid : b.valid = true := emitNots_valid _ _ p (pins_bounded _ p)
  have abWidth : a.inputWidth = b.inputWidth := tester_input x
  have both : (build x).cost.valid = true := parallel_valid a b outValid potValid abWidth
  obtain ⟨self, nWidth, _⟩ := nextOn x.start x.successor.zero_length
  have cWidth : (build x).cost.inputWidth = x.successor.inputWidth := activeWidth
  refine ⟨?_, nWidth, (fun v h => (nextOn v h).2.2), ?_⟩
  · simp [LocalOpt.Instance.valid, self, both, nWidth, cWidth]
  · intro v len
    have result := parallel_correct a b v outValid potValid abWidth (len.trans activeWidth.symm)
    have aEval : a.eval v = [!x.hasEdge v] := by
      have sem := emitNots_eval active v active.outputs (pins_bounded _ activeValid)
      calc
        a.eval v = (active.eval v).map Bool.not := sem
        _ = _ := by rw [show active.eval v = [x.hasEdge v] from (tester x valid v len).2]; rfl
    have bEval : b.eval v = (x.potential.eval v).map Bool.not :=
      emitNots_eval _ _ _ (pins_bounded _ p)
    change (a.parallel b).eval v = _
    rw [result.2, aEval, bEval]
    rfl

end TFNP.SinkOfDagToLocalOpt
