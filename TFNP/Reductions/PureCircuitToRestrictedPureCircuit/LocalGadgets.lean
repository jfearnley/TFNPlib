import TFNP.Problems.PureCircuit

/-!
# Local gate transformations for the PureCircuit restrictions

An input refinement may replace an indeterminate input by a pure value.
Every gate constraint on the original inputs follows from its constraint
on refined inputs. PURIFY fanout and double NOT give such refinements.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Appendix A.2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

abbrev Refines (original refined : Value) : Prop :=
  original = .indeterminate ∨ original = refined

theorem Refines.trans {a b c : Value} (first : Refines a b) (second : Refines b c) :
    Refines a c := by
  rcases first with unknown | rfl
  · exact Or.inl unknown
  · exact second

theorem purify_refines (input a b : Value) (h : Gate.acceptsPurify input a b = true) :
    Refines input a ∧ Refines input b := by
  revert h
  cases input <;> cases a <;> cases b <;> decide

theorem doubleNot_refines (input intermediate output : Value)
    (first : Gate.acceptsNot input intermediate = true)
    (second : Gate.acceptsNot intermediate output = true) : Refines input output := by
  revert first second
  cases input <;> cases intermediate <;> cases output <;> decide

theorem acceptsNot_of_refines (input refined out : Value)
    (stable : Refines input refined) (h : Gate.acceptsNot refined out = true) :
    Gate.acceptsNot input out = true := by
  revert stable h
  cases input <;> cases refined <;> cases out <;> decide

theorem acceptsPurify_of_refines (input refined l r : Value)
    (stable : Refines input refined) (h : Gate.acceptsPurify refined l r = true) :
    Gate.acceptsPurify input l r = true := by
  revert stable h
  cases input <;> cases refined <;> cases l <;> cases r <;> decide

theorem acceptsAnd_of_refines (a b a' b' out : Value)
    (left : Refines a a') (right : Refines b b') (h : Gate.acceptsAnd a' b' out = true) :
    Gate.acceptsAnd a b out = true := by
  revert left right h
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases out <;> decide

theorem acceptsNor_of_refines (a b a' b' out : Value)
    (left : Refines a a') (right : Refines b b') (h : Gate.acceptsNor a' b' out = true) :
    Gate.acceptsNor a b out = true := by
  revert left right h
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases out <;> decide

theorem nor_via_not_and (a b a' b' out : Value)
    (notA : Gate.acceptsNot a a' = true) (notB : Gate.acceptsNot b b' = true)
    (and : Gate.acceptsAnd a' b' out = true) : Gate.acceptsNor a b out = true := by
  revert notA notB and
  cases a <;> cases b <;> cases a' <;> cases b' <;> cases out <;> decide

end TFNP.PureCircuit
