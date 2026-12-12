import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitProgram

/-! # Evaluate the arithmetic gate blocks at fixed gate offsets -/

namespace TFNP.QuadraticKKT.Backpropagation

def GateEquations (v offset : Nat → Rat) (base : Nat) (gates : List AffineGate) : Prop :=
  ∀ j (inside : j < gates.length), v (base+j) = clip (gates[j].value v (offset (base+j)))

theorem GateEquations.split {v offset : Nat → Rat} {base : Nat} {a b : List AffineGate}
    (steps : GateEquations v offset base (a++b)) :
    GateEquations v offset base a ∧ GateEquations v offset (base+a.length) b := by
  constructor
  · intro j inside
    have eq := steps j (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left inside] at eq
    exact eq
  · intro j inside
    have eq := steps (a.length+j) (by simp only [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,Nat.add_assoc] at eq ⊢
    exact eq

theorem GateEquations.attach {v : Nat → Rat} {base : Nat} {gs : List (AffineGate × Rat)}
    (steps : ClippedValues v base gs) :
    GateEquations v (fun j => (gs[j-base]?.map Prod.snd).getD 0) base (gs.map Prod.fst) := by
  intro j inside
  have bound : j < gs.length := by simpa using inside
  have eq := steps j bound
  simpa only [List.getElem_map,Nat.add_sub_cancel_left,List.getElem?_eq_getElem bound,Option.map_some,Option.getD_some] using eq

theorem GateEquations.head {v offset : Nat → Rat} {base : Nat} {g : AffineGate} {gs : List AffineGate}
    (steps : GateEquations v offset base (g::gs)) :
    v base = clip (g.value v (offset base)) := by
  have eq := steps 0 (by simp)
  simpa only [Nat.add_zero,List.getElem_cons_zero] using eq

theorem GateEquations.tail {v offset : Nat → Rat} {base : Nat} {g : AffineGate} {gs : List AffineGate}
    (steps : GateEquations v offset base (g::gs)) :
    GateEquations v offset (base+1) gs := by
  intro j bound
  have eq := steps (j+1) (by simpa using bound)
  simpa only [List.getElem_cons_succ,show base+(j+1) = base+1+j by omega] using eq

@[simp] theorem constantGate_value (q : Rational) (v : Nat → Rat) (e : Rat) :
    (constantGate q).value v e = q.toRat+e := by
  simp [constantGate,AffineGate.value,AffineGate.linear]

@[simp] theorem scaleGate_value (wire : Nat) (a b : Rational) (v : Nat → Rat) (e : Rat) :
    (scaleGate wire a b).value v e = a.toRat*v wire+b.toRat+e := by
  simp [scaleGate,AffineGate.value,AffineGate.linear]

private theorem rational_two_neg_one : (⟨-1,1⟩ : Rational).toRat = -1 := by
  norm_num [Rational.toRat_eq_div]

private theorem rational_pair (l r : Nat) (a b c : Rational) (v : Nat → Rat) (e : Rat) :
    (⟨l,r,a,b,c⟩ : AffineGate).value v e = a.toRat*v l+b.toRat*v r+c.toRat+e := rfl

theorem minimumGates_evaluated (v offset : Nat → Rat) (l r base : Nat)
    (steps : GateEquations v offset base (minimumGates l r base))
    (left : 1/8 ≤ v l ∧ v l ≤ 7/8) (right : 1/8 ≤ v r ∧ v r ≤ 7/8)
    (noise : |offset base| ≤ 1/32) (finishNoise : |offset (base+1)| ≤ 1/32) :
    v (base+1) = min (v l-offset base+offset (base+1)) (v r+offset (base+1)) := by
  have one : (⟨1,1⟩ : Rational).toRat = 1 := by norm_num [Rational.toRat_eq_div]
  have zero : (⟨0,1⟩ : Rational).toRat = 0 := by norm_num [Rational.toRat_eq_div]
  have first := steps.head
  have second := steps.tail.head
  simp only [rational_pair,rational_two_neg_one,one,zero,one_mul,neg_one_mul,
    add_zero,← sub_eq_add_neg] at first second
  rw [second,first]
  exact clippedMinimum (v l) (v r) _ _ left right noise finishNoise

theorem maximumGates_evaluated (v offset : Nat → Rat) (l r base : Nat)
    (steps : GateEquations v offset base (maximumGates l r base))
    (left : 1/8 ≤ v l ∧ v l ≤ 7/8) (right : 1/8 ≤ v r ∧ v r ≤ 7/8)
    (noise : |offset base| ≤ 1/32) (finishNoise : |offset (base+1)| ≤ 1/32) :
    v (base+1) = max (v l+offset base+offset (base+1)) (v r+offset (base+1)) := by
  have one : (⟨1,1⟩ : Rational).toRat = 1 := by norm_num [Rational.toRat_eq_div]
  have zero : (⟨0,1⟩ : Rational).toRat = 0 := by norm_num [Rational.toRat_eq_div]
  have first := steps.head
  have second := steps.tail.head
  simp only [rational_pair,rational_two_neg_one,one,zero,one_mul,neg_one_mul,
    add_zero,← sub_eq_add_neg] at first second
  rw [second,first]
  exact clippedMaximum (v l) (v r) _ _ left right noise finishNoise

end TFNP.QuadraticKKT.Backpropagation
