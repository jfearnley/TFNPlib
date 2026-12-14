import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Recovery
import TFNP.Problems.GraphicalGame.Semantics

/-! # Exact rational interpretation of the mixed-strategy decoder -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PureCircuit

def Decoder.agrees (decoder : Decoder) (g : Gadgets) : Prop :=
  decoder.primary = g.primary ∧ decoder.copies = g.copies

theorem decoder_choices {decoder : Decoder} {g : Gadgets} (layout : decoder.agrees g)
    (p : Profile) (node : Nat) (hp : p.all Polymatrix.Rational.probability = true)
    (lowPositive : 0 < decoder.low.denominator) (highPositive : 0 < decoder.high.denominator) :
    decode decoder p node =
      if (∀ i ∈ g.inputs node, (probabilityAt p i).toRat ≤ decoder.low.toRat) then .zero
      else if (∀ i ∈ g.inputs node, decoder.high.toRat ≤ (probabilityAt p i).toRat) then .one
      else .indeterminate := by
  classical
  have low : ((g.inputs node).all (fun i => (probabilityAt p i).le decoder.low) = true) ↔
      ∀ i ∈ g.inputs node, (probabilityAt p i).toRat ≤ decoder.low.toRat := by
    rw [List.all_eq_true]
    apply forall₂_congr
    intro i _
    exact Rational.le_iff_of_pos (probabilityAt_unit hp i).1 lowPositive
  have high : ((g.inputs node).all (fun i => decoder.high.le (probabilityAt p i)) = true) ↔
      ∀ i ∈ g.inputs node, decoder.high.toRat ≤ (probabilityAt p i).toRat := by
    rw [List.all_eq_true]
    apply forall₂_congr
    intro i _
    exact Rational.le_iff_of_pos highPositive (probabilityAt_unit hp i).1
  unfold decode
  rw [layout.1, layout.2]
  change (if (g.inputs node).all (fun i => (probabilityAt p i).le decoder.low) then Value.zero
      else if (g.inputs node).all (fun i => decoder.high.le (probabilityAt p i)) then Value.one
      else Value.indeterminate) = _
  simp only [low, high]

theorem decoder_zero_iff {decoder : Decoder} {g : Gadgets} (layout : decoder.agrees g)
    (p : Profile) (node : Nat) (hp : p.all Polymatrix.Rational.probability = true)
    (lowPositive : 0 < decoder.low.denominator) (highPositive : 0 < decoder.high.denominator) :
    decode decoder p node = .zero ↔
      ∀ i ∈ g.inputs node, (probabilityAt p i).toRat ≤ decoder.low.toRat := by
  classical
  rw [decoder_choices layout p node hp lowPositive highPositive]
  split
  · simp_all
  · split <;> simp_all

theorem decoder_one_iff {decoder : Decoder} {g : Gadgets} (layout : decoder.agrees g)
    (p : Profile) (node : Nat) (hp : p.all Polymatrix.Rational.probability = true)
    (lowPositive : 0 < decoder.low.denominator) (highPositive : 0 < decoder.high.denominator)
    (separated : decoder.low.toRat < decoder.high.toRat) (primary : 0 < g.primary.length) :
    decode decoder p node = .one ↔
      ∀ i ∈ g.inputs node, decoder.high.toRat ≤ (probabilityAt p i).toRat := by
  classical
  rw [decoder_choices layout p node hp lowPositive highPositive]
  have member : g.slot node 0 ∈ g.inputs node :=
    List.mem_map.mpr ⟨0, List.mem_range.mpr primary, rfl⟩
  split
  · rename_i allLow
    have impossible : ¬ ∀ i ∈ g.inputs node, decoder.high.toRat ≤ (probabilityAt p i).toRat := by
      intro allHigh
      exact (not_le_of_gt separated) ((allHigh _ member).trans (allLow _ member))
    simp [impossible]
  · split <;> simp_all

end TFNP.RestrictedPureCircuitToGraphicalGame
