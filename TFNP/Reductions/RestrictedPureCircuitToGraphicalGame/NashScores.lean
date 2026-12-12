import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Concentration

/-! # Expected payoffs of the Nash-equilibrium gadgets -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit BernoulliCount

def population (width : Nat) (δ : Rat) (p : Nat → Rat) (node : Nat) : List Rat :=
  ((nashGadgets width δ).inputs node).map p

@[simp] theorem population_length (width : Nat) (δ : Rat) (p : Nat → Rat) (node : Nat) :
    (population width δ p node).length = width := by
  simp [population, Gadgets.inputs, nashGadgets]

theorem nash_not_scores (width : Nat) (δ : Rat) (p : Nat → Rat) (input out : Nat) :
    let c := passChance (population width δ p input) (1 / 2)
    (gatePlayer (nashGadgets width δ) out (.not input out)).value p false = c ∧
      (gatePlayer (nashGadgets width δ) out (.not input out)).value p true = 1 - c := by
  let ps := population width δ p input
  have falsePay := countTable_complement (fun v => !majority width v) ps 0
  have truePay := countTable_value (fun v => !majority width v) ps 0 true
  have size : ps.length = width := population_length ..
  rw [size] at falsePay truePay
  simp only [Nat.zero_add, beq_true] at truePay
  have event : (fun v => indicator (!majority width v)) =
      (fun v => indicator (!passes ps.length (1 / 2) v)) := by
    funext v
    rw [majority_eq_passes, population_length]
  rw [event, expect_not_pass] at truePay
  change (countTable (fun v => !majority width v) width 0).value ps false = passChance ps (1 / 2) ∧
    (countTable (fun v => !majority width v) width 0).value ps true = 1 - passChance ps (1 / 2)
  exact ⟨by rw [falsePay, truePay, sub_sub_cancel], truePay⟩

theorem nash_and_scores (width : Nat) (δ : Rat) (p : Nat → Rat) (a b out : Nat) :
    let c := passChance (population width δ p a) (1 / 2) * passChance (population width δ p b) (1 / 2)
    (gatePlayer (nashGadgets width δ) out (.and a b out)).value p false = 1 - c ∧
      (gatePlayer (nashGadgets width δ) out (.and a b out)).value p true = c := by
  let ps := population width δ p a
  let qs := population width δ p b
  have falsePay := conjunctionTable_complement (majority width) (majority width) ps qs 0
  have truePay := conjunctionTable_value_one (majority width) (majority width) ps qs 0
  have sizeP : ps.length = width := population_length ..
  have sizeQ : qs.length = width := population_length ..
  rw [sizeP, sizeQ] at falsePay truePay
  simp only [Nat.zero_add] at truePay
  have event (v : Nat) : indicator (majority width v) = indicator (passes width (1 / 2) v) := by
    rw [majority_eq_passes]
  simp only [event] at truePay
  unfold passChance
  simp only [population_length]
  simp only [gatePlayer, Player.value, List.map_append]
  change (conjunctionTable (majority width) (majority width) width width 0).value (ps ++ qs) false = _ ∧
    (conjunctionTable (majority width) (majority width) width width 0).value (ps ++ qs) true = _
  exact ⟨falsePay.trans (congrArg (1 - ·) truePay), truePay⟩

private theorem threshold_scores (width : Nat) (δ : Rat) (p : Nat → Rat) (node : Nat) (target : Rat) :
    let ps := population width δ p node
    (countTable (passes width target) width 0).value ps false = 1 - passChance ps target ∧
      (countTable (passes width target) width 0).value ps true = passChance ps target := by
  let ps := population width δ p node
  have falsePay := countTable_complement (passes width target) ps 0
  have truePay := countTable_value (passes width target) ps 0 true
  have size : ps.length = width := population_length ..
  rw [size] at falsePay truePay
  simp only [Nat.zero_add, beq_true] at truePay
  unfold passChance
  simp only [population_length]
  exact ⟨falsePay.trans (congrArg (1 - ·) truePay), truePay⟩

theorem nash_purify_low_scores (width : Nat) (δ : Rat) (p : Nat → Rat) (a l r : Nat) :
    let c := passChance (population width δ p a) (1 / 2 - δ / 2)
    (gatePlayer (nashGadgets width δ) l (.purify a l r)).value p false = 1 - c ∧
      (gatePlayer (nashGadgets width δ) l (.purify a l r)).value p true = c := by
  simp only [gatePlayer, Player.value, beq_self_eq_true, ↓reduceIte]
  exact threshold_scores width δ p a _

theorem nash_purify_high_scores (width : Nat) (δ : Rat) (p : Nat → Rat) (a l r : Nat)
    (different : r ≠ l) :
    let c := passChance (population width δ p a) (1 / 2 + δ / 2)
    (gatePlayer (nashGadgets width δ) r (.purify a l r)).value p false = 1 - c ∧
      (gatePlayer (nashGadgets width δ) r (.purify a l r)).value p true = c := by
  have unequal := Bool.eq_false_iff.mpr (mt beq_iff_eq.mp different)
  simp only [gatePlayer, Player.value, unequal, Bool.false_eq_true, ↓reduceIte]
  exact threshold_scores width δ p a _

end TFNP.RestrictedPureCircuitToGraphicalGame
