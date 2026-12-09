import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.LocalGadgets

/-!
# Weak sorting of PureCircuit values

An insertion schedule uses one comparator per remaining wire. Replacing a
comparator by robust AND and OR preserves every pure output from the ideal
execution on the order zero, indeterminate, one.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Lemma 3.4 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

def Value.rank : Value → Nat
  | .zero => 0
  | .indeterminate => 1
  | .one => 2

def lower (a b : Value) : Value := if a.rank ≤ b.rank then a else b
def upper (a b : Value) : Value := if a.rank ≤ b.rank then b else a

def acceptsOr (a b out : Value) : Bool :=
  if a == .one || b == .one then out == .one
  else if a == .zero && b == .zero then out == .zero
  else true

theorem or_via_nor_not (a b s out : Value) (first : Gate.acceptsNor a b s = true)
    (second : Gate.acceptsNot s out = true) : acceptsOr a b out = true := by
  revert first second
  cases a <;> cases b <;> cases s <;> cases out <;> decide

private theorem and_refines_iff (a b out : Value) :
    Gate.acceptsAnd a b out = true ↔ Refines (lower a b) out := by
  cases a <;> cases b <;> cases out <;> decide

private theorem or_refines_iff (a b out : Value) :
    acceptsOr a b out = true ↔ Refines (upper a b) out := by
  cases a <;> cases b <;> cases out <;> decide

private theorem or_of_refines (a b x y out : Value)
    (hx : Refines a x) (hy : Refines b y) (h : acceptsOr x y out = true) :
    acceptsOr a b out = true := by
  revert hx hy h
  cases a <;> cases b <;> cases x <;> cases y <;> cases out <;> decide

def insertIdeal (a : Value) : List Value → List Value
  | [] => [a]
  | x :: xs => lower a x :: insertIdeal (upper a x) xs

def sortIdeal : List Value → List Value
  | [] => []
  | x :: xs => insertIdeal x (sortIdeal xs)

theorem insertIdeal_perm (a : Value) (xs : List Value) :
    (insertIdeal a xs).Perm (a :: xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have order := List.Perm.cons (lower a x) (ih (upper a x))
    change (insertIdeal a (x :: xs)).Perm (a :: x :: xs)
    apply order.trans
    by_cases h : a.rank ≤ x.rank
    · simp [lower, upper, h]
    · simpa [lower, upper, h] using (List.Perm.swap a x xs)

private theorem lower_le_left (a b : Value) : (lower a b).rank ≤ a.rank := by
  unfold lower
  split <;> omega

private theorem lower_le_right (a b : Value) : (lower a b).rank ≤ b.rank := by
  unfold lower
  split <;> omega

private theorem lower_le_upper (a b : Value) : (lower a b).rank ≤ (upper a b).rank := by
  by_cases h : a.rank ≤ b.rank
  · simp [lower, upper, h]
  · simpa [lower, upper, h] using (Nat.lt_of_not_ge h).le

theorem insertIdeal_ordered (a : Value) (xs : List Value)
    (ordered : xs.Pairwise (fun b c => b.rank ≤ c.rank)) :
    (insertIdeal a xs).Pairwise (fun b c => b.rank ≤ c.rank) := by
  induction xs generalizing a with
  | nil => simp [insertIdeal]
  | cons x xs ih =>
    obtain ⟨head_le, tail⟩ := List.pairwise_cons.mp ordered
    refine List.pairwise_cons.mpr ⟨?_, ih (upper a x) tail⟩
    intro y hy
    have source := (insertIdeal_perm (upper a x) xs).mem_iff.mp hy
    rcases List.mem_cons.mp source with rfl | later
    · exact lower_le_upper a x
    · exact (lower_le_right a x).trans (head_le y later)

theorem sortIdeal_perm (xs : List Value) : (sortIdeal xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (insertIdeal_perm x _).trans (List.Perm.cons x ih)

theorem sortIdeal_ordered (xs : List Value) : (sortIdeal xs).Pairwise (fun b c => b.rank ≤ c.rank) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertIdeal_ordered x _ ih

inductive InsertCheck : Value → List Value → List Value → Prop
  | nil (a : Value) : InsertCheck a [] [a]
  | cons {a x lo hi : Value} {xs ys : List Value} :
      Gate.acceptsAnd a x lo = true → acceptsOr a x hi = true →
      InsertCheck hi xs ys → InsertCheck a (x :: xs) (lo :: ys)

inductive SortCheck : List Value → List Value → Prop
  | nil : SortCheck [] []
  | cons {x : Value} {xs mid result : List Value} :
      SortCheck xs mid → InsertCheck x mid result → SortCheck (x :: xs) result

theorem InsertCheck.refines {a : Value} {xs ys : List Value} (h : InsertCheck a xs ys)
    {a' : Value} {xs' : List Value} (prior : Refines a' a) (before : List.Forall₂ Refines xs' xs) :
    List.Forall₂ Refines (insertIdeal a' xs') ys := by
  induction h generalizing a' xs' with
  | nil _ => cases before; exact .cons prior .nil
  | @cons a x lo hi xs ys hLow hHigh tail ih =>
    cases before with
    | @cons x' _ xs' _ refines rest =>
      have l := (and_refines_iff a' x' lo).mp
        (acceptsAnd_of_refines _ _ _ _ _ prior refines hLow)
      have r := (or_refines_iff a' x' hi).mp (or_of_refines _ _ _ _ _ prior refines hHigh)
      exact .cons l (ih r rest)

theorem SortCheck.refines {xs ys : List Value} (h : SortCheck xs ys) :
    List.Forall₂ Refines (sortIdeal xs) ys := by
  induction h with
  | nil => exact .nil
  | cons _ insertion ih => exact insertion.refines (Or.inr rfl) ih

end TFNP.PureCircuit
