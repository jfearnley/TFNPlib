import TFNP.Reductions.ConsensusHalvingToTucker.Labels
import TFNP.Reductions.ConsensusHalvingToTucker.Recover
import TFNP.Reductions.ConsensusHalvingToTucker.Size

/-!
# Consensus Halving reduces to Tucker

A prefix painting on the mesh gives a signed partition. Neighbors change
little mass and antipodal boundary points reverse all signs. The largest
imbalance label therefore makes a complementary pair certify balanced cuts.

## References

Deligkas, Filos-Ratsikas and Hollender, Proposition 3.2 of
[Two's Company, Three's a Crowd: Consensus-Halving for a Constant Number of Agents](https://arxiv.org/pdf/2007.15125#page=15).
-/

namespace TFNP.ConsensusHalving

open PTime.Encoding

private theorem opposite_mesh_labels (x : Instance) (p q : Bits)
    (pValid : Tucker.pointValid (buildMeshTucker x) p = true) (qValid : Tucker.pointValid (buildMeshTucker x) q = true) :
    Tucker.oppositeLabels (buildMeshTucker x) .grid p q = true ↔
      (labelBits (x, p)).headD false ≠ (labelBits (x, q)).headD false ∧
      Tucker.labelIndex x.agents.length (labelBits (x, p)) = Tucker.labelIndex x.agents.length (labelBits (x, q)) := by
  let seed := (meshInputs x).map fun _ => false
  have inputWidth := (meshLabel_correct x seed (List.length_map _)).2.1
  have correct (b : Bits) (good : Tucker.pointValid (buildMeshTucker x) b = true) :
      (buildMeshTucker x).labeling.eval b = labelBits (x, b) := by
    simp only [Tucker.pointValid, Bool.and_eq_true, beq_iff_eq] at good
    exact (meshLabel_correct x b (good.1.trans inputWidth)).2.2.2
  have count : (buildMeshTucker x).bounds.length = x.agents.length := List.length_map _
  simp only [Tucker.oppositeLabels, Tucker.Variant.usesSigns, Bool.false_eq_true, ↓reduceIte,
    correct p pValid, correct q qValid, count, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]

private theorem balanced_of_complements (x : Instance) (valid : x.valid = true) (p q : Bits)
    (nonempty : x.agents ≠ []) (near : Tucker.near (buildMeshTucker x) p q = true)
    (signs : (labelBits (x, p)).headD false ≠ (labelBits (x, q)).headD false)
    (index : Tucker.labelIndex x.agents.length (labelBits (x, p)) = Tucker.labelIndex x.agents.length (labelBits (x, q))) :
    x.agents.all (balanced x.epsilon (recoverCuts (x, p))) = true := by
  let i := Tucker.labelIndex x.agents.length (labelBits (x, p))
  let pScore := fun a => (signedDifference a (imbalancePartition x p).firstSign (recoverCuts (x, p))).toRat
  let qScore := fun a => (signedDifference a (imbalancePartition x q).firstSign (recoverCuts (x, q))).toRat
  obtain ⟨pBound, pMaximal, pSign⟩ := meshLabel_selection x valid p nonempty
  have qChoice := meshLabel_selection x valid q nonempty
  simp only [← index] at qChoice
  obtain ⟨_, _, qSign⟩ := qChoice
  let a := x.agents[i]'pBound
  have delta := near_imbalance x valid a (List.getElem_mem _) p q near
  change |pScore a - qScore a| ≤ x.epsilon.toRat at delta
  have epsilonPos : 0 < x.epsilon.toRat := by
    simp only [Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    rw [Rational.toRat_eq_div]
    exact div_pos (by exact_mod_cast valid.1.2) (by exact_mod_cast valid.1.1)
  have aBound : |pScore a| ≤ x.epsilon.toRat := by
    by_cases pZero : pScore a = 0
    · simp [pZero, epsilonPos.le]
    by_cases qZero : qScore a = 0
    · simpa [qZero] using delta
    change pScore a ≠ 0 → _ at pSign
    change qScore a ≠ 0 → _ at qSign
    rw [pSign pZero, qSign qZero] at signs
    change (decide (0 < pScore a)) ≠ decide (0 < qScore a) at signs
    by_cases pAbove : 0 < pScore a
    · have qBelow : qScore a ≤ 0 := by simpa [pAbove] using signs
      rw [abs_of_nonneg pAbove.le]
      linarith [(abs_le.mp delta).2]
    · have qAbove : 0 < qScore a := by simpa [pAbove] using signs
      rw [abs_of_nonpos (le_of_not_gt pAbove)]
      linarith [(abs_le.mp delta).1]
  apply List.all_eq_true.mpr
  intro agent present
  have each : |pScore agent| ≤ x.epsilon.toRat := (pMaximal agent present).trans aBound
  have den : ∀ point ∈ recoverCuts (x, p), 0 < point.denominator := by
    intro point h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    simp [mesh]
  have epsilonDen : 0 < x.epsilon.denominator := by
    simp only [Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1
  have blocks : agent.all Block.valid = true := by
    simp only [Instance.valid, Bool.and_eq_true] at valid
    have check := List.all_eq_true.mp valid.2 agent present
    simp only [agentValid, Bool.and_eq_true] at check
    exact check.1
  have diffDen := (difference_semantics agent _ blocks den).1
  let d := difference agent (recoverCuts (x, p))
  let absolute : Rational := ⟨Int.ofNat d.numerator.natAbs, d.denominator⟩
  have unsignedEq : absolute.toRat = |d.toRat| := by
    rw [Rational.toRat_eq_div, Rational.toRat_eq_div, abs_div, abs_of_nonneg (by positivity : (0 : Rat) ≤ d.denominator)]
    change (↑(d.numerator.natAbs : Int) : Rat) / d.denominator = _
    rw [Int.natCast_natAbs, Int.cast_abs]
  change absolute.le x.epsilon = true
  apply (Rational.le_iff_of_pos (a := absolute) diffDen epsilonDen).mpr
  rw [unsignedEq]
  unfold pScore signedDifference at each
  split at each
  · exact each
  · simpa only [Rational.negate_toRat, abs_neg] using each

private theorem recoverMeshAnswer_correct (x : Instance) (answer : Tucker.Answer)
    (solution : Tucker.IsSolution .grid (buildMeshTucker x) answer) : IsSolution x (recoverMeshAnswer (x, answer)) := by
  by_cases valid : x.valid = true
  · by_cases nonempty : x.agents ≠ []
    · have emptyTest : (!x.agents.isEmpty) = true := by simpa using nonempty
      have targetValid := buildMeshTucker_valid x emptyTest
      cases answer with
      | invalidInstance => simp [Tucker.IsSolution, Tucker.checkWith, targetValid] at solution
      | signCluster _ => simp [Tucker.IsSolution, Tucker.checkWith, Tucker.Variant.usesSigns] at solution
      | boundaryViolation p q =>
        simp only [Tucker.IsSolution, Tucker.checkWith, Bool.and_eq_true, Bool.not_eq_true'] at solution
        obtain ⟨⟨⟨⟨⟨_, _⟩, pValid⟩, qValid⟩, anti⟩, opposite⟩ := solution
        obtain ⟨index, sign⟩ := meshLabels_antipodal x valid p q nonempty anti
        have neg : (labelBits (x, p)).headD false ≠ (labelBits (x, q)).headD false := by
          rw [sign]
          cases (labelBits (x, p)).headD false <;> decide
        have yes := (opposite_mesh_labels x p q pValid qValid).mpr ⟨neg, index⟩
        rw [yes] at opposite
        contradiction
      | complementary p q =>
        simp only [Tucker.IsSolution, Tucker.checkWith, Bool.and_eq_true] at solution
        obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, pValid⟩, qValid⟩, near⟩, opos⟩ := solution
        obtain ⟨sign, index⟩ := (opposite_mesh_labels x p q pValid qValid).mp opos
        simp only [recoverMeshAnswer, IsSolution, check, valid, Bool.true_and, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨recoverCuts_fit x p, recoverCuts_count x p⟩, recoverCuts_ordered x p⟩,
          balanced_of_complements x valid p q nonempty near sign index⟩
    · have empty : x.agents = [] := not_ne_iff.mp nonempty
      have noCuts (p : Bits) : recoverCuts (x, p) = [] := List.length_eq_zero_iff.mp
        (Nat.le_zero.mp (by simpa [empty] using recoverCuts_count x p))
      have recoverEmpty : recoverMeshAnswer (x, answer) = .cuts [] := by
        cases answer <;> simp [recoverMeshAnswer, valid, noCuts]
      have fit : (Answer.cuts []).encodedLength ≤ x.cutoff := by
        have bound := recoverCuts_fit x []
        simpa only [noCuts] using bound
      simp [recoverEmpty, IsSolution, check, valid, fit, empty, orderedCuts, Rational.le, Rational.zero, Rational.one]
  · simp [IsSolution, check, recoverMeshAnswer, valid]

noncomputable def toTucker : Reduction problem (Tucker.problem .grid) where
  map := buildMeshTucker
  recover := recoverMeshAnswer
  map_certified := ⟨buildMeshTuckerCertificate⟩
  recover_certified := ⟨recoverMeshAnswerCertificate⟩
  correct := recoverMeshAnswer_correct

end TFNP.ConsensusHalving
