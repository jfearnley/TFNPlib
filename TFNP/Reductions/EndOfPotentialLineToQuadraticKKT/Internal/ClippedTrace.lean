import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ExtractAddress

/-! # Local equations for an evaluated clipped circuit -/

namespace TFNP.QuadraticKKT.Backpropagation

def ClippedValues (values : Nat → Rat) (base : Nat) (gates : List (AffineGate × Rat)) : Prop :=
  ∀ j (inside : j < gates.length),
    values (base+j) = clip (gates[j].1.value values gates[j].2)

theorem runClipped_append (a b : List (AffineGate × Rat)) (i : Nat) (x : Nat → Rat) :
    runClipped (a++b) i x = runClipped b (i+a.length) (runClipped a i x) := by
  induction a generalizing i x with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨g,offset⟩
    simp only [List.cons_append,runClipped,List.length_cons,ih]
    rw [show i+1+as.length = i+(as.length+1) by omega]

theorem ClippedValues.split {values : Nat → Rat} {base : Nat} {a b : List (AffineGate × Rat)}
    (steps : ClippedValues values base (a++b)) :
    ClippedValues values base a ∧ ClippedValues values (base+a.length) b := by
  constructor
  · intro j inside
    have eq := steps j (by simp only [List.length_append]; omega)
    rw [List.getElem_append_left inside] at eq
    exact eq
  · intro j inside
    have eq := steps (a.length+j) (by simp only [List.length_append]; omega)
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,Nat.add_assoc] at eq ⊢
    exact eq

theorem CircuitReady.append {base : Nat} {a b : List AffineGate}
    (aReady : CircuitReady base a) (bReady : CircuitReady (base+a.length) b) :
    CircuitReady base (a++b) := by
  induction a generalizing base with
  | nil => exact bReady
  | cons a as ih =>
    exact ⟨aReady.1,ih aReady.2 (by
      rw [show base+1+as.length = base+(as.length+1) by omega]
      exact bReady)⟩

theorem runClipped_values (gates : List (AffineGate × Rat)) (base : Nat) (x : Nat → Rat)
    (ready : CircuitReady base (gates.map Prod.fst)) :
    ClippedValues (runClipped gates base x) base gates := by
  induction gates generalizing base x with
  | nil => intro j inside; simp at inside
  | cons a as ih =>
    rcases a with ⟨g,offset⟩
    intro j inside
    let y := enterValue g offset base x
    let output := runClipped as (base+1) y
    cases j with
    | zero =>
      obtain ⟨left,right,_,_,_⟩ := ready.1
      have reads (k : Nat) (h : k < base) : output k = x k := by
        dsimp only [output,y]
        rw [runClipped_before as (base+1) k _ (by omega),
          enterValue,Function.update_of_ne h.ne]
      change output base = clip (g.value output offset)
      have eq : g.value output offset = g.value x offset := by
        unfold AffineGate.value AffineGate.linear
        rw [reads _ left,reads _ right]
      rw [eq]
      unfold output y
      rw [runClipped_before as (base+1) base _ (by omega),enterValue,Function.update_self]
    | succ j =>
      have bound : j < as.length := by simpa using inside
      have eq := ih (base+1) y ready.2 j bound
      change output (base+(j+1)) = clip (((g,offset)::as)[j+1].1.value output ((g,offset)::as)[j+1].2)
      have index : base+(j+1) = base+1+j := by omega
      simpa only [index,List.getElem_cons_succ] using eq

end TFNP.QuadraticKKT.Backpropagation
