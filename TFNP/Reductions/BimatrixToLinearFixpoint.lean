import TFNP.Problems.Bimatrix
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint

/-!
# Exact bimatrix equilibrium reduces to a linear fixed point

Apply the projected payoff update for the corresponding two-player
polymatrix game. Every accepted fixed point recovers a budgeted exact
equilibrium. The construction permits arbitrary rational payoff entries.
-/

namespace TFNP.BimatrixToLinearFixpoint

open PTime.Encoding Polymatrix

def build (g : Bimatrix.Instance) : LinearFixpoint.Instance := buildLinearFixpoint g.val

def recover (p : Bimatrix.Instance × LinearFixpoint.Answer) : Profile :=
  recoverFixedPoint (p.1.val, p.2)

private theorem build_certified :
    Certified Bimatrix.problem.encoding LinearFixpoint.problem.encoding build :=
  ⟨retypeCertificate buildLinearFixpoint_tm_certificate Subtype.val build
    (fun _ => rfl) (fun _ => rfl)⟩

private theorem recover_certified :
    Certified (pairEncoding Bimatrix.problem.encoding LinearFixpoint.problem.answerEncoding)
      Bimatrix.problem.answerEncoding recover := by
  have cert := PolymatrixWSNEToLinearFixpoint.gameRecoveryInput.adapt recoverFixedPoint_tm_certificate
  exact ⟨retypeCertificate cert (fun p => (p.1.val, p.2)) recover
    (fun _ => rfl) (fun _ => rfl)⟩

end TFNP.BimatrixToLinearFixpoint

namespace TFNP

open BimatrixToLinearFixpoint in
def bimatrixToLinearFixpointReduction : Reduction Bimatrix.problem LinearFixpoint.problem where
  map := build
  recover := recover
  map_certified := build_certified
  recover_certified := recover_certified
  correct g z accepted :=
    PolymatrixWSNEToLinearFixpoint.recoveredProfile_checked Rational.zero (by simp)
      g.val g.property.1 z accepted

end TFNP
