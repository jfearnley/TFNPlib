import TFNP.Problems.RestrictedPolymatrixWSNE.Profiles
import TFNP.Reductions.RestrictedPureCircuitToRestrictedPolymatrixWSNE.Normalization

/-!
# Recovery from an accepted rational profile

For every accepted profile below the strict one-third threshold, decode
each pure action as a Boolean value and each mixed action as indeterminate.
The resulting assignment passes the restricted PureCircuit verifier.
-/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PureCircuit Polymatrix PTime.Encoding

def recover (input : RestrictedPureCircuit.Instance × List TFNP.Rational) :
    RestrictedPureCircuit.Answer :=
  if input.1.valid then .assignment (recoverAssignment input.2)
  else .invalidInstance

ptime_compile recover

/-- Decoding the stored rationals agrees with decoding the semantic profile. -/
theorem assignment_eq (x : RestrictedPureCircuit.Instance) (profile : List TFNP.Rational)
    (width : profile.length = x.circuit.nodes.length)
    (positive : ∀ i < profile.length, 0 < (probabilityAt profile i).denominator) :
    recoverAssignment profile = decodedAssignment x (fun i => (probabilityAt profile i).toRat) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < profile.length
  · have range : i < (List.range x.circuit.nodes.length).length := by simpa [← width] using hi
    have value := decodeRational_correct (probabilityAt profile i) (ne_of_gt (positive i hi))
    simp only [recoverAssignment, decodedAssignment, List.getElem?_map,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem range, Option.map_some,
      List.getElem_range]
    change some (decodeRational profile[i]) = some (decode (probabilityAt profile i).toRat)
    congr 1
    simpa only [probabilityAt, List.getElem?_eq_getElem hi, Option.getD_some] using value
  · have range : (List.range x.circuit.nodes.length).length ≤ i := by
      simpa only [List.length_range, ← width] using Nat.le_of_not_gt hi
    simp only [recoverAssignment, decodedAssignment, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt hi), List.getElem?_eq_none range, Option.map_none]

theorem recover_of_checkedProfile (x : RestrictedPureCircuit.Instance) (ε : TFNP.Rational)
    (threshold : ε.toRat < 1 / 3) (profile : List TFNP.Rational)
    (accepted : checkProfile ε (build x) profile = true) :
    RestrictedPureCircuit.IsSolution x (recover (x, profile)) := by
  by_cases valid : x.valid = true
  · have proof := checkProfile_sound ε (build x) profile accepted
    obtain ⟨width, bounded, support⟩ := proof
    change profile.length = x.circuit.nodes.length at width
    have good := decoded_gates x (fun i => (probabilityAt profile i).toRat) ε.toRat valid threshold
      bounded support
    have positive : ∀ i < profile.length, 0 < (probabilityAt profile i).denominator := by
      have h := accepted
      simp only [checkProfile, Bool.and_eq_true, List.all_eq_true] at h
      exact fun i _ => (probabilityAt_unit profile h.1.1.2 i).1
    have len : (recoverAssignment profile).length = x.circuit.nodes.length := by
      simpa only [recoverAssignment, List.length_map] using width
    simp only [recover, valid, ↓reduceIte]
    simp only [RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check,
      Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨valid, len⟩, by rw [assignment_eq x profile width positive]; exact good⟩
  · simp [recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, valid]

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE
