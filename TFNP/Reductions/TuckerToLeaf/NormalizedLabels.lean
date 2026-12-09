import TFNP.Reductions.TuckerToLeaf.PointEncoding
import TFNP.Reductions.TuckerToLeaf.SimplexLabels

/-!
# Antipodal labeling and witness recovery on the refined grid

Normalize the boundary labels by reading one representative of each
antipodal pair. A discrepancy with the input labeling gives a boundary
violation. A complementary edge for the normalized labels therefore
gives either that violation or a complementary pair on the input grid.
-/

namespace TFNP.Tucker

open PTime.Encoding

def SignedLabel.flip (label : SignedLabel) : SignedLabel := (label.1, !label.2)

def readLabel (input : Instance × Bits) : SignedLabel :=
  let (x, point) := input
  let wires := x.labeling.eval point
  (labelIndex x.bounds.length wires, wires.headD false)

def normalizedLabel (input : Instance × RefinedPoint) : SignedLabel :=
  let (x, point) := input
  if refinedRoundUp point then (readLabel (x, roundedPoint (x, refinedReflect point))).flip
  else readLabel (x, roundedPoint (x, point))

theorem normalizedLabel_reflect (x : Instance) (point : RefinedPoint)
    (positive : ∀ p ∈ point, 0 < p.2) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2)
    (boundary : refinedBoundary point = true) :
    normalizedLabel (x, refinedReflect point) = (normalizedLabel (x, point)).flip := by
  have switch := refinedRoundUp_reflect point positive fits boundary
  have twice := refinedReflect_twice point fits
  have flip_flip (label : SignedLabel) : label.flip.flip = label := by simp [SignedLabel.flip]
  cases up : refinedRoundUp point <;> simp [normalizedLabel, switch, up, twice, flip_flip]

theorem normalizedLabel_axis (x : Instance) (point : RefinedPoint) (nonempty : x.bounds ≠ []) :
    (normalizedLabel (x, point)).1 < x.bounds.length := by
  have axes : 0 < x.bounds.length := List.length_pos_iff.mpr nonempty
  simp only [normalizedLabel]
  split <;> exact Nat.mod_lt _ axes

def boundaryWitness (input : Instance × RefinedPoint) : Option Answer :=
  let (x, point) := input
  if refinedRoundUp point then
    let vertex := roundedPoint (x, point)
    let opposite := roundedPoint (x, refinedReflect point)
    if labelsOpposite (readLabel (x, vertex)) (readLabel (x, opposite)) then none
    else some (.boundaryViolation vertex opposite)
  else none

private theorem labelsOpposite_eq (a b : SignedLabel) : labelsOpposite a b = true ↔ a = b.flip := by
  rcases a with ⟨i, s⟩
  rcases b with ⟨j, t⟩
  cases s <;> cases t <;> simp [labelsOpposite, SignedLabel.flip]

private theorem oppositeLabels_eq (x : Instance) (p q : Bits) :
    oppositeLabels x .grid p q = labelsOpposite (readLabel (x, p)) (readLabel (x, q)) := by
  simp [oppositeLabels, readLabel, labelsOpposite, Variant.usesSigns, Bool.and_comm]

private theorem valid_positive (x : Instance) (valid : x.valid .grid = true) : ∀ k ∈ x.bounds, 0 < k := by
  simp only [Instance.valid, Bool.and_eq_true, Variant.usesSquare, Bool.not_false, Bool.true_or, Bool.and_true] at valid
  intro k present
  exact of_decide_eq_true (List.all_eq_true.mp valid.1.1.1.2 k present)

private theorem pWidth (x : Instance) (p : Bits) (valid : pointValid x p = true) : p.length = x.labeling.inputWidth := by
  simp only [pointValid, Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.1

private theorem complementary_fits (x : Instance) (p q : Bits)
    (pOK : pointValid x p = true) (qOK : pointValid x q = true) :
    (Answer.complementary p q).encodedLength ≤ x.cutoff := by
  have h : x.labeling.inputWidth + 1 ≤ (x.labeling.inputWidth + 1) * (x.labeling.inputWidth + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x.labeling.inputWidth + 1) (Nat.succ_pos x.labeling.inputWidth)
  simp only [Answer.encodedLength, Instance.cutoff, pWidth x p pOK, pWidth x q qOK]
  omega

private theorem boundaryWitness_correct (x : Instance) (valid : x.valid .grid = true)
    (point : RefinedPoint) (bounds : point.map Prod.snd = x.bounds) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2)
    (a : Answer) (found : boundaryWitness (x, point) = some a) : IsSolution .grid x a := by
  let p := roundedPoint (x, point)
  let q := roundedPoint (x, refinedReflect point)
  by_cases up : refinedRoundUp point = true
  · have boundary := refinedBoundary_of_roundUp point up
    have pOK := roundedPoint_valid x .grid valid point bounds fits
    have qOK := roundedPoint_valid x .grid valid (refinedReflect point)
      ((refinedReflect_bounds point).trans bounds) (refinedReflect_fits point)
    have anti := roundedPoint_antipodal x point bounds fits (valid_positive x valid) boundary
    change pointValid x p = true at pOK
    change pointValid x q = true at qOK
    change antipodalPair x p q = true at anti
    have pOpposite (notOpp : labelsOpposite (readLabel (x, p)) (readLabel (x, q)) ≠ true) :
        oppositeLabels x .grid p q = false := Bool.eq_false_iff.mpr (oppositeLabels_eq x p q ▸ notOpp)
    simp only [boundaryWitness, up, ↓reduceIte] at found
    change (if labelsOpposite (readLabel (x, p)) (readLabel (x, q)) then none else
      some (.boundaryViolation p q)) = some a at found
    by_cases opposite : labelsOpposite (readLabel (x, p)) (readLabel (x, q)) = true
    · simp [opposite] at found
    · have identified : Answer.boundaryViolation p q = a := by
        simpa only [ite_eq_right opposite, Option.some.injEq] using found
      subst a
      have fit := complementary_fits x p q pOK qOK
      have small : (Answer.boundaryViolation p q).encodedLength ≤ x.cutoff := by
        simp only [Answer.encodedLength] at fit ⊢
        omega
      simp [IsSolution, checkWith, valid, small, pOK, qOK, anti, pOpposite opposite]
  · simp [boundaryWitness, up] at found

private theorem normal_eq_of_no_boundaryWitness (x : Instance) (point : RefinedPoint)
    (noneFound : boundaryWitness (x, point) = none) : normalizedLabel (x, point) = readLabel (x, roundedPoint (x, point)) := by
  by_cases up : refinedRoundUp point = true
  · have opposite : labelsOpposite (readLabel (x, roundedPoint (x, point)))
        (readLabel (x, roundedPoint (x, refinedReflect point))) = true := by
      by_contra notOpposite
      simp [boundaryWitness, up, notOpposite] at noneFound
    simp only [normalizedLabel, up, ↓reduceIte]
    exact ((labelsOpposite_eq _ _).mp opposite).symm
  · simp [normalizedLabel, up]

def recoverComplement (input : Instance × RefinedPoint × RefinedPoint) : Answer :=
  let (x, p, q) := input
  match boundaryWitness (x, p) with
  | some a => a
  | none =>
    match boundaryWitness (x, q) with
    | some a => a
    | none => .complementary (roundedPoint (x, p)) (roundedPoint (x, q))

theorem recoverComplement_correct (x : Instance) (valid : x.valid .grid = true) (p q : RefinedPoint)
    (pBounds : p.map Prod.snd = x.bounds) (qBounds : q.map Prod.snd = x.bounds)
    (pFits : ∀ pair ∈ p, pair.1 ≤ 2 * pair.2) (qFits : ∀ pair ∈ q, pair.1 ≤ 2 * pair.2)
    (nearby : ∀ pair ∈ p.zip q, pair.1.1 ≤ pair.2.1 + 1 ∧ pair.2.1 ≤ pair.1.1 + 1)
    (opposite : labelsOpposite (normalizedLabel (x, p)) (normalizedLabel (x, q)) = true) :
    IsSolution .grid x (recoverComplement (x, p, q)) := by
  simp only [recoverComplement]
  split
  · rename_i a found
    exact boundaryWitness_correct x valid p pBounds pFits a found
  · rename_i noneP
    split
    · rename_i a found
      exact boundaryWitness_correct x valid q qBounds qFits a found
    · rename_i noneQ
      have pOK := roundedPoint_valid x .grid valid p pBounds pFits
      have qOK := roundedPoint_valid x .grid valid q qBounds qFits
      have near := roundedPoint_near x p q pBounds qBounds pFits qFits nearby
      have fit := complementary_fits x _ _ pOK qOK
      rw [normal_eq_of_no_boundaryWitness x p noneP, normal_eq_of_no_boundaryWitness x q noneQ,
        ← oppositeLabels_eq] at opposite
      simp [IsSolution, checkWith, valid, pOK, qOK, near, fit, opposite, Variant.usesSigns]

end TFNP.Tucker
