import TFNP.Problems.Tucker.SignCluster
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RoundedLabel
import Mathlib.Data.List.Forall2

/-! # ND-Strong Tucker witnesses extracted from rounded samples -/

namespace TFNP.NDStrongTucker

theorem roundedPoint_near {x : Instance} {left right : Bits} (shape : validShape x = true)
    (leftSize : left.length = (sampleAxes x).length) (rightSize : right.length = (sampleAxes x).length)
    (close : ∀ i < x.bounds.length,
      disagreements ((left.drop (i * rowWidth x)).take (rowWidth x))
        ((right.drop (i * rowWidth x)).take (rowWidth x)) ≤ x.bounds.length) :
    Tucker.near x (roundedPoint x left) (roundedPoint x right) = true := by
  rw [Tucker.near, roundedPoint_coordinates shape, roundedPoint_coordinates shape]
  have pairs := roundedCoordinates_near leftSize rightSize close
  apply List.all_eq_true.mpr
  rintro ⟨a, b⟩ mem
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using List.forall₂_zip pairs mem

def sampleCluster (x : Instance) (samples : List Bits) : Answer :=
  .signCluster (Tucker.selectCluster x (samples.map (roundedPoint x)))

theorem sampleCluster_solution {x : Instance} (good : valid x = true) (samples : List Bits)
    (sized : ∀ p ∈ samples, p.length = (sampleAxes x).length)
    (close : ∀ p ∈ samples, ∀ q ∈ samples, ∀ i < x.bounds.length,
      disagreements ((p.drop (i * rowWidth x)).take (rowWidth x))
        ((q.drop (i * rowWidth x)).take (rowWidth x)) ≤ x.bounds.length)
    (cover : Tucker.coversSigns x (samples.map (roundedPoint x)) = true) : IsSolution x (sampleCluster x samples) := by
  obtain ⟨shape, circuit⟩ := Bool.and_eq_true_iff.mp good
  have dims : 2 ≤ x.bounds.length := of_decide_eq_true (Bool.and_eq_true_iff.mp shape).1
  obtain ⟨count, subset, signs⟩ := Tucker.selectCluster_correct dims cover
  change validShape x && Tucker.checkWith .strong (x, sampleCluster x samples) = true
  rw [Bool.and_eq_true]
  refine ⟨shape, Tucker.signCluster_solution circuit rfl count ?_ ?_ signs⟩
  · intro p member
    obtain ⟨bits, _, rfl⟩ := List.mem_map.mp (subset p member)
    exact roundedPoint_valid good bits
  · intro p hp q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (subset p hp)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (subset q hq)
    exact roundedPoint_near shape (sized a ha) (sized b hb) (close a ha b hb)

theorem roundedPoint_antipodal {x : Instance} {samples : Bits} (shape : validShape x = true)
    (sized : samples.length = (sampleAxes x).length)
    (edge : ∃ k ∈ roundedCoordinates x samples, k = 0 ∨ k = 7) :
    Tucker.antipodalPair x (roundedPoint x samples) (roundedPoint x (samples.map Bool.not)) = true := by
  have allSeven : ∀ k ∈ x.bounds, k = 7 := fun k mem =>
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp shape).2 k mem)
  have pairs := roundedCoordinates_reflect sized
  simp only [Tucker.antipodalPair, Bool.and_eq_true, roundedPoint_coordinates shape, List.all_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨a, b⟩, bound⟩ mem
    obtain ⟨pair, present⟩ := List.of_mem_zip mem
    rw [allSeven bound present]
    have reverse : (b, a) ∈ (roundedCoordinates x (samples.map Bool.not)).zip (roundedCoordinates x samples) := by
      rw [← List.zip_swap]
      exact List.mem_map.mpr ⟨(a, b), pair, rfl⟩
    exact beq_iff_eq.mpr ((Nat.add_comm a b).trans (List.forall₂_zip pairs reverse))
  · obtain ⟨k, member, faces⟩ := edge
    obtain ⟨i, coord⟩ := List.getElem?_of_mem member
    have inside : i < x.bounds.length := by
      have h := (List.getElem?_eq_some_iff.mp coord).1
      simpa only [roundedCoordinates_length] using h
    let bound := x.bounds[i]
    have pair : (k, bound) ∈ (roundedCoordinates x samples).zip x.bounds :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨coord, List.getElem?_eq_getElem inside⟩)
    exact ⟨(k, bound), pair, by
      have eq := allSeven bound (List.getElem_mem inside)
      simpa [eq] using faces⟩

theorem reflectedSample_solution {x : Instance} {samples : Bits} (good : valid x = true)
    (sized : samples.length = (sampleAxes x).length)
    (edge : ∃ k ∈ roundedCoordinates x samples, k = 0 ∨ k = 7)
    (violated : (roundedLabel (x, samples)).map Bool.not ≠ roundedLabel (x, samples.map Bool.not)) :
    IsSolution x (.boundaryViolation (roundedPoint x samples) (roundedPoint x (samples.map Bool.not))) := by
  obtain ⟨shape, circuit⟩ := Bool.and_eq_true_iff.mp good
  have point := roundedPoint_valid good samples
  have across := roundedPoint_valid good (samples.map Bool.not)
  have pLen := beq_iff_eq.mp (Bool.and_eq_true_iff.mp point).1
  have qLen := beq_iff_eq.mp (Bool.and_eq_true_iff.mp across).1
  have antipodal := roundedPoint_antipodal shape sized edge
  have bound : (Tucker.Answer.boundaryViolation (roundedPoint x samples) (roundedPoint x (samples.map Bool.not))).encodedLength ≤
      x.cutoff := by simp only [Tucker.Answer.encodedLength, Tucker.Instance.cutoff, pLen, qLen]; nlinarith
  simp only [roundedLabel] at violated
  simp [IsSolution, check, shape, Tucker.checkWith, circuit, bound, point, across, antipodal,
    Tucker.oppositeLabels, Tucker.Variant.usesSigns, violated]

end TFNP.NDStrongTucker
