import TFNP.Core.Composition

/-! # A certificate for a fixed encoded value -/

namespace TFNP.LinearFixpoint

open PTime.Encoding PTime.TM

noncomputable def constantCertificate {α β : Type}
    (inEnc : BinaryEncoding α) (outEnc : BinaryEncoding β) (result : β) :
    @Certificate α (fun _ => β) inEnc (fun _ => outEnc) (fun _ => result) :=
  retypeCertificate (Raw.constant (outEnc.encode result)) inEnc.encode (fun _ => result)
    (fun _ => rfl) (fun _ => rfl)

end TFNP.LinearFixpoint
