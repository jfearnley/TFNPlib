import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockEvaluation

/-! # Replay a local block from its verified gate equations -/

namespace TFNP.QuadraticKKT.Backpropagation

def attachOffsets (offset : Nat → Rat) : Nat → List AffineGate → List (AffineGate × Rat)
  | _, [] => []
  | base, gate::rest => (gate,offset base)::attachOffsets offset (base+1) rest

theorem attachOffsets_gates (offset : Nat → Rat) (base : Nat) (gates : List AffineGate) :
    (attachOffsets offset base gates).map Prod.fst = gates := by
  induction gates generalizing base with
  | nil => rfl
  | cons gate rest ih => simp only [attachOffsets,List.map_cons,ih]

theorem attachOffsets_bounded (offset : Nat → Rat) (base : Nat) (gates : List AffineGate)
    (noise : Rat) (bounded : ∀ j, |offset j| ≤ noise) :
    ∀ p ∈ attachOffsets offset base gates, |p.2| ≤ noise := by
  induction gates generalizing base with
  | nil => simp [attachOffsets]
  | cons gate rest ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact bounded base
    · exact ih (base+1) _ later

/-- Once all local equations hold, replaying the block at the same
values and offsets leaves every wire unchanged. -/
theorem GateEquations.replay {v offset : Nat → Rat} {base : Nat} {gates : List AffineGate}
    (steps : GateEquations v offset base gates) :
    runClipped (attachOffsets offset base gates) base v = v := by
  induction gates generalizing base with
  | nil => rfl
  | cons gate rest ih =>
    have same : enterValue gate (offset base) base v = v := by
      funext j
      by_cases eq : j = base
      · subst j
        rw [enterValue,Function.update_self]
        exact steps.head.symm
      · exact Function.update_of_ne eq _ _
    rw [attachOffsets,runClipped,same]
    exact ih steps.tail

theorem GateEquations.readInputs {v : Nat → Rat} {inputs : List Nat} {bits : Bits}
    (words : inputs.map v = bits.map BooleanArithmetic.bit) :
    ∀ j (inside : j < inputs.length), v inputs[j] = BooleanArithmetic.bit (bits[j]?.getD false) := by
  intro j inside
  have length : bits.length = inputs.length := by
    simpa only [List.length_map] using congrArg List.length words.symm
  have fit : j < bits.length := by rwa [length]
  have eq := congrArg (fun l : List Rat => l[j]?) words
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem fit,Option.map_some,
    Option.some.injEq] at eq
  simpa only [List.getElem?_eq_getElem fit,Option.getD_some] using eq

end TFNP.QuadraticKKT.Backpropagation
