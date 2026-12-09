import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.Synthesis

/-!
# From two-dimensional Strong Tucker to ND-Strong Tucker

Fold both axes of the source square until every axis has eight positions.
The target labeling circuit retains the sign information needed to lift an
antipodal boundary violation or a sign-covering cluster to the source.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §4.2 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP

open PTime.Encoding StrongTuckerFolding

noncomputable def twoDimensionalStrongTuckerToNDStrongTucker :
    Reduction (Tucker.problem .strongSquare) NDStrongTucker.problem :=
  Reduction.ofCompiled buildFolded recoverFolded ⟨buildFoldedCertificate⟩
    (PairInput.ofCanonical foldedRecoveryEncoding (by
      intro x answer
      change constructor 0 (Tucker.Instance.binaryEncoding.encode x ++ (Tucker.Answer.binaryEncoding.encode answer ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recoverFoldedTucker_tm_certificate⟩ buildFolded_correct

end TFNP
