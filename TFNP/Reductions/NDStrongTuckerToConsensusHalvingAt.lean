import TFNP.Reductions.NDStrongTuckerToConsensusHalving.ConstructionCertificates

/-!
# ND-Strong Tucker reduces to approximate Consensus Halving

Disjoint valuation intervals enforce the gates of several copies of the
labeling circuit. The cut budget guarantees enough reliable copies to
recover a sign-covering cluster or an antipodal boundary violation.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §5 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP

noncomputable def ndStrongTuckerToConsensusHalvingAt (epsilon : Rational)
    (denominator : 0 < epsilon.denominator) (positive : 0 < epsilon.numerator)
    (small : epsilon.toRat < 1 / 5) :
    Reduction NDStrongTucker.problem (ConsensusHalving.fixedProblem epsilon) where
  map := NDStrongTucker.valuationAgents
  recover := NDStrongTucker.recoverValuation
  map_certified := ⟨NDStrongTucker.valuationAgentsCertificate⟩
  recover_certified := ⟨NDStrongTucker.recoverySeedFraming.adapt NDStrongTucker.recoverValuationCertificate⟩
  correct x a := NDStrongTucker.recoverValuation_correct denominator positive small x a

end TFNP
