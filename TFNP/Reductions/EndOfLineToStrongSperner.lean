import TFNP.Reductions.EndOfLineToStrongSperner.LabelMapCertificate
import TFNP.Reductions.EndOfLineToStrongSperner.RecoveryCertificate

/-!
# EndOfLine reduces to StrongSperner

Route the retained arcs in two dimensions, replace crossings by disjoint
turns, and refine the displacement colors to sign labels. Two fold schedules
reduce the grid side to eight. A sign-covering witness supplies a nearby
candidate line endpoint.

## References

Chen and Deng, §5 of [On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/download/),
give the planar routing construction. Deligkas, Fearnley, Hollender and
Melissourgos give the unary StrongSperner formulation in §3.2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://doi.org/10.1145/3678166).
-/

namespace TFNP

open PTime.Encoding PlanarPath

private theorem lineToSperner_correct (x : EndOfLine.Instance) (answer : StrongSperner.Answer)
    (accepted : StrongSperner.IsSolution (synthesizedLabel x) answer) :
    EndOfLine.IsSolution x (recoverFoldedLine (x,answer)) :=
  recoverFoldedLine_correct x (synthesizedLabel x) answer (synthesizedLabel_valid x) rfl
    (foldedLabelAxes_length x) (synthesizedLabel_point x) accepted

noncomputable def endOfLineToStrongSpernerReduction :
    Reduction (endOfLine : Problem) (strongSperner : Problem) := by
  let frame : PairInput EndOfLine.Instance.binaryEncoding StrongSperner.Answer.binaryEncoding :=
    PairInput.ofCanonical foldedRecoveryInputEncoding (by
      intro x answer
      change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++
        (StrongSperner.Answer.binaryEncoding.encode answer ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact Reduction.ofCompiled synthesizedLabel recoverFoldedLine ⟨synthesizedLabelCertificate⟩
    frame ⟨recoverFoldedLineCertificate⟩ lineToSperner_correct

end TFNP
