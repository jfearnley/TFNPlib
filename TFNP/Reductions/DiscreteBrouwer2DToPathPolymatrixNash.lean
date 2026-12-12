import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Correctness
import TFNP.Problems.DiscreteBrouwer2D.Verifier

/-!
# Two-dimensional discrete Brouwer reduces to exact Nash equilibrium on a path

Thicken the grid boundary, then sample the coloring with an eight-register
arithmetic program. A 20-action caterpillar game implements these registers
and sends its outputs back to its inputs. Join adjacent spine and leaf
players to obtain a 400-action path. Every accepted path equilibrium gives
a solution of the discrete Brouwer instance.

## Reference

Deligkas, Fearnley and Savani, §§3–6 of
[Path Polymatrix Games are PPAD-hard](https://arxiv.org/abs/2002.12119v2).
-/

namespace TFNP

open PTime.Encoding DiscreteBrouwer2DToPathPolymatrixNash.Internal

ptime_encoding pathRecoveryInputEncoding : DiscreteBrouwer2D.Instance × Polymatrix.Profile

noncomputable def discreteBrouwer2DToPathPolymatrixNashReduction :
    Reduction discreteBrouwer2D (pathPolymatrixNash 400) :=
  let input : PairInput DiscreteBrouwer2D.Instance.binaryEncoding Polymatrix.probabilityProfileEncoding :=
    PairInput.ofCanonical pathRecoveryInputEncoding (by
      intro g p
      change constructor 0 (DiscreteBrouwer2D.Instance.binaryEncoding.encode g ++
        (Polymatrix.probabilityProfileEncoding.encode p ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  Reduction.ofCompiled build recover ⟨buildCertificate⟩ input ⟨recover_tm_certificate⟩ correct

end TFNP
