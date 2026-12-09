import TFNP.Data.Polymatrix

/-! # Payoffs and mixed strategies depend on legal coordinates -/

namespace TFNP.Polymatrix

theorem Game.actionPayoff_congr (g : Game) (valid : g.valid = true) (p q : Nat → Nat → Rat)
    (agree : ∀ i < g.actions.length, ∀ a < g.actionCount i, p i a = q i a) (i a : Nat) :
    g.actionPayoff p i a = g.actionPayoff q i a := by
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true] at valid
  have expected (m : PayoffMatrix) (j : Nat) (hj : j < g.actions.length) :
      m.expected a (g.actionCount j) (p j) = m.expected a (g.actionCount j) (q j) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    rw [agree j hj b (List.mem_range.mp hb)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro edge member
  have endpoints := valid.2 edge member
  simp only [Edge.valid, Bool.and_eq_true, decide_eq_true_eq] at endpoints
  unfold Edge.actionPayoff
  split
  · exact expected edge.leftPayoff edge.right endpoints.1.1.1.2
  · split
    · exact expected edge.rightPayoff edge.left endpoints.1.1.1.1
    · rfl

theorem Game.mixedProfile_of_agrees (g : Game) {p q : Nat → Nat → Rat}
    (agree : ∀ i < g.actions.length, ∀ a < g.actionCount i, p i a = q i a)
    (mixed : g.MixedProfile p) : g.MixedProfile q := by
  intro i hi
  obtain ⟨nonnegative, mass⟩ := mixed i hi
  refine ⟨fun a ha => agree i hi a ha ▸ nonnegative a ha, ?_⟩
  have same := List.map_congr_left (fun a ha => agree i hi a (List.mem_range.mp ha))
  rw [← same, mass]

theorem Game.wellSupported_of_agrees (g : Game) (valid : g.valid = true) {ε : Rat} {p q : Nat → Nat → Rat}
    (agree : ∀ i < g.actions.length, ∀ a < g.actionCount i, p i a = q i a)
    (supported : g.WellSupported ε p) : g.WellSupported ε q := by
  intro i hi a ha b hb positive
  rw [← g.actionPayoff_congr valid p q agree i b, ← g.actionPayoff_congr valid p q agree i a]
  exact supported i hi a ha b hb ((agree i hi a ha).symm ▸ positive)

end TFNP.Polymatrix
