import TFNP.Reductions.OPDCToUniqueForwardEOPL.PointWires

/-!
# Stepping between ordered OPDC slices

These lemmas turn a fixed prefix, duplicate fixed points, an outward step,
and two neighboring opposing directions into the corresponding OPDC answers.

## References

Appendix B.1 of [Unique End of Potential Line](https://arxiv.org/abs/1811.03841).
-/

namespace TFNP.OPDC.SliceWalk

deriving instance ReflBEq, LawfulBEq for Direction

def directionsAt (x : Instance) (p : GridPoint) : Bits := x.directions.eval (encodePoint x p)

def fixedAt (x : Instance) (i : Nat) (p : GridPoint) : Bool :=
  let directions := directionsAt x p
  ((x.bounds.take i).zipIdx.map Prod.snd).all fun j => directionAt directions j == .stay

def direction (x : Instance) (i : Nat) (p : GridPoint) : Direction := directionAt (directionsAt x p) i

def gridCheck (x : Instance) (p : GridPoint) : Bool :=
  p.length == x.bounds.length && (p.zip x.bounds).all fun (coord, bound) => coord ≤ bound

theorem gridCheck_iff (x : Instance) (p : GridPoint) : gridCheck x p = true ↔ InGrid x p := by
  simp only [InGrid, gridCheck, List.forall₂_iff_zip, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · exact fun ⟨width, all⟩ => ⟨width, fun {_ _} member => all _ member⟩
  · exact fun ⟨width, all⟩ => ⟨width, fun _ member => all member⟩

def coord (p : GridPoint) (axis : Nat) : Nat := p[axis]?.getD 0

def digit (i : Nat) : Option GridPoint → Nat
  | none => 0
  | some p => coord p i + 1

theorem fixedAt_eq_fixedPrefix (x : Instance) (i : Nat) (p : GridPoint) (bound : i ≤ x.bounds.length) :
    fixedAt x i p = fixedPrefix (directionsAt x p) i := by
  simp only [fixedAt, fixedPrefix, List.zipIdx_map_snd, List.range_eq_range', List.length_take,
    min_eq_left bound]

theorem fixedAt_succ_iff (x : Instance) (i : Nat) (p : GridPoint) (axis : i < x.bounds.length) :
    fixedAt x (i+1) p = true ↔ fixedAt x i p = true ∧ direction x i p = .stay := by
  rw [fixedAt_eq_fixedPrefix x (i+1) p axis, fixedAt_eq_fixedPrefix x i p axis.le]
  simp [direction, fixedPrefix, List.range_succ, List.all_append, Bool.and_eq_true, beq_iff_eq, and_comm]

theorem fixedPoint_answer {x : Instance} {p : GridPoint} (valid : x.valid = true)
    (fits : InGrid x p) (fixed : fixedAt x x.bounds.length p = true) :
    IsSolution x (.fixedPoint (encodePoint x p)) := by
  rw [fixedAt_eq_fixedPrefix x _ p le_rfl] at fixed
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨valid, check_encodePoint valid fits⟩, fixed⟩

def duplicateAnswer (x : Instance) (i : Nat) (p q : GridPoint) : Answer :=
  .duplicate (x.bounds.take i |>.map fun _ => ()) (encodePoint x p) (encodePoint x q)

theorem duplicateAnswer_correct {x : Instance} {i : Nat} {p q : GridPoint} (valid : x.valid = true)
    (pOK : InGrid x p) (qOK : InGrid x q) (positive : 0 < i) (bound : i ≤ x.bounds.length)
    (fixedP : fixedAt x i p = true) (fixedQ : fixedAt x i q = true)
    (suffix : p.drop i = q.drop i) (distinct : p ≠ q) : IsSolution x (duplicateAnswer x i p q) := by
  have encodedDistinct : encodePoint x p ≠ encodePoint x q := fun same =>
    distinct (encodePoint_injective pOK qOK same)
  rw [fixedAt_eq_fixedPrefix x i p bound] at fixedP
  rw [fixedAt_eq_fixedPrefix x i q bound] at fixedQ
  simp only [IsSolution, duplicateAnswer, check, sliceCheck, List.length_map, List.length_take,
    min_eq_left bound, coordinates_encodePoint pOK, coordinates_encodePoint qOK, check_encodePoint valid pOK,
    check_encodePoint valid qOK, valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    positive, bound, suffix, and_self, true_and, and_true]
  exact ⟨⟨encodedDistinct, fixedP⟩, fixedQ⟩

private def sliceTicks (x : Instance) (i : Nat) : List Unit := (x.bounds.take (i + 1)).map fun _ => ()

private theorem sliceTicks_length {x : Instance} {i : Nat} (fits : i < x.bounds.length) :
    (sliceTicks x i).length = i+1 := by
  simp [sliceTicks, min_eq_left (Nat.succ_le_of_lt fits)]

def outwardAnswer (x : Instance) (i : Nat) (p : GridPoint) : Answer :=
  .outward (sliceTicks x i) (encodePoint x p)

theorem outwardAnswer_correct {x : Instance} {i : Nat} {p : GridPoint} (valid : x.valid = true)
    (fits : InGrid x p) (axis : i < p.length) (fixed : fixedAt x i p = true)
    (outward : (p[i] = 0 ∧ direction x i p = .down) ∨
      (p[i] = x.bounds[i]'(fits.length_eq ▸ axis) ∧ direction x i p = .up)) :
    IsSolution x (outwardAnswer x i p) := by
  have length := sliceTicks_length (fits.length_eq ▸ axis)
  have bound : i < x.bounds.length := fits.length_eq ▸ axis
  rw [fixedAt_eq_fixedPrefix x i p bound.le] at fixed
  simp only [IsSolution, outwardAnswer, check, sliceCheck, length, Nat.add_sub_cancel,
    coordinates_encodePoint fits, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    check_encodePoint valid fits, valid, List.getElem?_eq_getElem axis, List.getElem?_eq_getElem bound, Option.getD_some]
  exact ⟨⟨⟨⟨trivial, Nat.succ_pos _, Nat.succ_le_of_lt bound⟩, trivial⟩, fixed⟩, outward⟩

def opposingAnswer (x : Instance) (i : Nat) (p q : GridPoint) : Answer :=
  .opposing (sliceTicks x i) (encodePoint x p) (encodePoint x q)

theorem opposingAnswer_correct {x : Instance} {i : Nat} {p q : GridPoint} (valid : x.valid = true)
    (pOK : InGrid x p) (qOK : InGrid x q) (fits : i < p.length)
    (fixedP : fixedAt x i p = true) (fixedQ : fixedAt x i q = true)
    (suffix : p.drop (i+1) = q.drop (i+1))
    (next : q[i]'(qOK.length_eq.symm ▸ pOK.length_eq ▸ fits) = p[i]+1)
    (up : direction x i p = .up) (down : direction x i q = .down) :
    IsSolution x (opposingAnswer x i p q) := by
  have bound : i < x.bounds.length := pOK.length_eq ▸ fits
  have qFits : i < q.length := qOK.length_eq.symm ▸ bound
  rw [fixedAt_eq_fixedPrefix x i p bound.le] at fixedP
  rw [fixedAt_eq_fixedPrefix x i q bound.le] at fixedQ
  simp only [IsSolution, opposingAnswer, check, sliceCheck, sliceTicks_length bound, Nat.add_sub_cancel,
    coordinates_encodePoint pOK, coordinates_encodePoint qOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    check_encodePoint valid pOK, check_encodePoint valid qOK, valid,
    List.getElem?_eq_getElem fits, List.getElem?_eq_getElem qFits, Option.getD_some]
  have validSlice := (show True ∧ 0 < i+1 ∧ i+1 ≤ x.bounds.length from ⟨trivial, Nat.succ_pos _, Nat.succ_le_of_lt bound⟩)
  exact ⟨⟨⟨⟨⟨⟨⟨⟨validSlice, trivial⟩, trivial⟩, suffix⟩, next⟩, fixedP⟩, fixedQ⟩, up⟩, down⟩

end TFNP.OPDC.SliceWalk
