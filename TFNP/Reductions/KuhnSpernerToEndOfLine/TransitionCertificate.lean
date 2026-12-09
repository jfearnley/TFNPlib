import TFNP.Problems.KuhnSperner.Verifier
import TFNP.Reductions.KuhnSpernerToEndOfLine.Program
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface

/-! # PTime execution of the oriented Kuhn transition -/

namespace TFNP.KuhnSperner

open LinearFixpoint PTime PTime.TM

ptime_encoding transitionInputEncoding : TransitionInput

ptime_compile cellColor as kuhnCellColor
ptime_compile cellColors as kuhnCellColors
ptime_compile transition as kuhnTransition

noncomputable def rawTransitionCertificate :
    @Certificate TransitionInput (fun _ => Bits) transitionInputEncoding (fun _ => Raw.encoding) transition := by
  let typed : @Certificate TransitionInput (fun _ => Bits) transitionInputEncoding
      (fun _ => gridTransitionOutputEncoding) transition := kuhnTransition_tm_certificate
  exact (Raw.deserializeBoolList gridTransitionOutputEncoding gridTransitionOutputEncoding_agrees).comp typed

end TFNP.KuhnSperner
