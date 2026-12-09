import TFNP.Reductions.OPDCToUniqueForwardEOPL.SliceSteps

/-!
# Brackets for a midpoint search inside an ordered slice

In an `(i+1)`-slice, each query solves an `i`-slice at a chosen coordinate.
The resulting point determines the direction at `i`. Every branch keeps the
query result as a witness. An interval of length one between its bracket
endpoints gives an OPDC violation. Virtual endpoints let the same check
handle the grid boundary.
-/

namespace TFNP.OPDC.SliceWalk

structure Bracket where
  lower : Option GridPoint
  upper : Option GridPoint

def Bracket.left (b : Bracket) (i : Nat) : Nat := digit i b.lower

def Bracket.right (b : Bracket) (x : Instance) (i : Nat) : Nat :=
  match b.upper with
  | none => (x.bounds[i]?).getD 0 + 2
  | some p => coord p i + 1

def Bracket.mid (b : Bracket) (x : Instance) (i : Nat) : Nat :=
  (b.left i + b.right x i) / 2

def SlicePoint (x : Instance) (i : Nat) (suffix : List Nat) (p : GridPoint) : Prop :=
  InGrid x p ∧ fixedAt x i p = true ∧ p.drop (i+1) = suffix

def Bracket.Checked (b : Bracket) (x : Instance) (i : Nat) (suffix : List Nat) : Prop :=
  b.left i < b.right x i ∧
    (∀ p, b.lower = some p → SlicePoint x i suffix p ∧ direction x i p = .up) ∧
    (∀ p, b.upper = some p → SlicePoint x i suffix p ∧ direction x i p = .down)

def Bracket.initial : Bracket := ⟨none, none⟩

theorem Bracket.initial_checked (x : Instance) (i : Nat) (suffix : List Nat) :
    Bracket.initial.Checked x i suffix := by
  refine ⟨?_, fun _ h => by contradiction, fun _ h => by contradiction⟩
  simp [left, right, initial, digit]

private theorem midpoint_between {lo hi : Nat} (wide : lo + 1 < hi) :
    lo < (lo+hi)/2 ∧ (lo+hi)/2 < hi := by omega

theorem Bracket.mid_bounds {b : Bracket} {x : Instance} {i : Nat} {suffix : List Nat}
    (checked : b.Checked x i suffix) (axis : i < x.bounds.length)
    (wide : b.left i+1 < b.right x i) :
    0 < b.mid x i ∧ b.mid x i ≤ x.bounds[i]+1 := by
  have inside := midpoint_between wide
  refine ⟨by unfold mid; omega, ?_⟩
  cases h : b.upper with
  | none =>
    have rightEq : b.right x i = x.bounds[i]+2 := by simp [right, h, List.getElem?_eq_getElem axis]
    unfold mid
    omega
  | some p =>
    have pFits := (checked.2.2 p h).1.1
    have index : i < p.length := pFits.length_eq.symm ▸ axis
    have limit := pFits.get index axis
    have rightEq : b.right x i = p[i]+1 := by
      simp [right, h, coord, List.getElem?_eq_getElem index]
    change p[i] ≤ x.bounds[i] at limit
    unfold mid
    omega

theorem Bracket.setLower_checked {b : Bracket} {x : Instance} {i : Nat} {suffix : List Nat} {p : GridPoint}
    (checked : b.Checked x i suffix) (wide : b.left i+1 < b.right x i)
    (atMid : coord p i + 1 = b.mid x i) (point : SlicePoint x i suffix p) (up : direction x i p = .up) :
    ({b with lower := some p} : Bracket).Checked x i suffix := by
  refine ⟨?_, ?_, checked.2.2⟩
  · simpa only [left, digit, right, atMid, mid] using (midpoint_between wide).2
  · intro q eq
    obtain rfl := Option.some.inj eq
    exact ⟨point, up⟩

theorem Bracket.setUpper_checked {b : Bracket} {x : Instance} {i : Nat} {suffix : List Nat} {p : GridPoint}
    (checked : b.Checked x i suffix) (wide : b.left i+1 < b.right x i)
    (atMid : coord p i + 1 = b.mid x i) (point : SlicePoint x i suffix p) (down : direction x i p = .down) :
    ({b with upper := some p} : Bracket).Checked x i suffix := by
  refine ⟨?_, checked.2.1, ?_⟩
  · simpa only [left, right, atMid, mid] using (midpoint_between wide).1
  · intro q eq
    obtain rfl := Option.some.inj eq
    exact ⟨point, down⟩

def Bracket.violation (b : Bracket) (x : Instance) (i : Nat) : Answer :=
  match b.lower, b.upper with
  | some p, some q => opposingAnswer x i p q
  | some p, none | none, some p => outwardAnswer x i p
  | none, none => .invalidInstance

theorem Bracket.violation_correct {b : Bracket} {x : Instance} {i : Nat} {suffix : List Nat}
    (valid : x.valid = true) (axis : i < x.bounds.length) (checked : b.Checked x i suffix)
    (adjacent : b.left i+1 = b.right x i) : IsSolution x (b.violation x i) := by
  cases lower : b.lower with
  | none =>
    cases upper : b.upper with
    | none => simp [left, right, digit, lower, upper, List.getElem?_eq_getElem axis] at adjacent
    | some q =>
      obtain ⟨⟨qFits, fixedQ, _⟩, down⟩ := checked.2.2 q upper
      have qi : i < q.length := qFits.length_eq.symm ▸ axis
      have bottom : q[i] = 0 := by
        simpa [left, right, digit, lower, upper, coord, List.getElem?_eq_getElem qi] using adjacent.symm
      simpa only [violation, lower, upper] using
        outwardAnswer_correct valid qFits qi fixedQ (Or.inl ⟨bottom, down⟩)
  | some p =>
    obtain ⟨⟨pFits, fixedP, pSuffix⟩, up⟩ := checked.2.1 p lower
    have pi : i < p.length := pFits.length_eq.symm ▸ axis
    cases upper : b.upper with
    | none =>
      have top : p[i] = x.bounds[i] := by
        simpa [left, right, digit, lower, upper, coord, List.getElem?_eq_getElem pi,
          List.getElem?_eq_getElem axis, Nat.add_assoc] using adjacent
      simpa only [violation, lower, upper] using outwardAnswer_correct valid pFits pi fixedP (Or.inr ⟨top, up⟩)
    | some q =>
      obtain ⟨⟨qFits, fixedQ, qSuffix⟩, down⟩ := checked.2.2 q upper
      have qi : i < q.length := qFits.length_eq.symm ▸ axis
      have neighbor : q[i] = p[i]+1 := by
        simpa [left, right, digit, lower, upper, coord, List.getElem?_eq_getElem pi,
          List.getElem?_eq_getElem qi] using adjacent.symm
      simpa only [violation, lower, upper] using
        opposingAnswer_correct valid pFits qFits pi fixedP fixedQ (pSuffix.trans qSuffix.symm) neighbor up down

end TFNP.OPDC.SliceWalk
