import TFNP.Reductions.RePolymatrixToReBimatrix.ConditionedPayoffs

/-!
# Relating executable recovery to conditioning

The algorithm reads the primary pair at the player's rank on its side.
Its normalized rational output agrees with the conditional probabilities
used by the payoff comparison.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open RestrictedPolymatrixWSNE (GameData)

theorem side_mem (x : GameData) {i : Nat} (hi : i < x.game.players.length) :
    i ∈ side x (colorAt x.colors i) :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hi, beq_self_eq_true _⟩

theorem side_length_le (x : GameData) (player : Bool) : (side x player).length ≤ sideSize x := by
  cases player
  · exact Nat.le_max_left ..
  · exact Nat.le_max_right ..

theorem side_rank_lt (x : GameData) {i : Nat} (hi : i < x.game.players.length) :
    (side x (colorAt x.colors i)).idxOf i < sideSize x :=
  (List.idxOf_lt_length_of_mem (side_mem x hi)).trans_le (side_length_le _ _)

@[simp] theorem recoverProfile_length (x : GameData) (p : Profile) :
    (recoverProfile (x, p)).length = x.game.players.length := by
  simp [recoverProfile]

private theorem recoverProfile_value (x : GameData) (p : Profile) {i : Nat}
    (hi : i < x.game.players.length) :
    let player := colorAt x.colors i
    let j := (side x player).idxOf i
    probabilityAt (recoverProfile (x, p)) i =
      conditionalOne (p.prob player.toNat (movePosition (sideSize x) (.primary j false)))
        (p.prob player.toNat (movePosition (sideSize x) (.primary j true))) := by
  dsimp only
  unfold probabilityAt recoverProfile
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  cases colorAt x.colors i <;>
    simp [movePosition]

private theorem conditionalOne_valid (a b : Rational) : (conditionalOne a b).valid = true :=
  Rational.normalize_valid _

/-- Each entry in the executable recovery is the probability of action
one conditioned on the appropriate primary pair. -/
theorem recoverProfile_conditioned (x : RePolymatrix.Instance) (p : Profile) (ε : Rat)
    (mixed : checkMixedProfile (buildGame x.val) p = true)
    (supported : (buildGame x.val).WellSupported ε p.toRat)
    (small : ε < lowerMass (sideSize x.val) / 3) {i : Nat} (hi : i < x.val.game.players.length) :
    let player := colorAt x.val.colors i
    let j := (side x.val player).idxOf i
    (probabilityAt (recoverProfile (x.val, p)) i).toRat =
      conditionedOne (sideSize x.val) (p.toRat player.toNat) j := by
  dsimp only
  let n := sideSize x.val
  let player := colorAt x.val.colors i
  let j := (side x.val player).idxOf i
  have inside : j < n := side_rank_lt _ hi
  have count : j < indexCount n := by unfold indexCount; omega
  have mixedSem := checkMixedProfile_sound _ _ mixed
  have positive := (lowerMass_pos n).trans_le (equilibrium_mass_bound x p.toRat ε mixedSem supported small player j count)
  have den (a : Nat) : 0 < (p.prob player.toNat a).denominator :=
    (probabilityAt_unit (p.row player.toNat) (checkMixedProfile_probabilities _ _ mixed player.toNat) a).1
  let low := movePosition n (.primary j false)
  let high := movePosition n (.primary j true)
  have pairPos : 0 < (p.prob player.toNat low).toRat + (p.prob player.toNat high).toRat := by
    rw [groupMass, ite_eq_left inside] at positive
    exact positive
  rw [recoverProfile_value _ _ hi]
  change (conditionalOne (p.prob player.toNat low) (p.prob player.toNat high)).toRat = _
  rw [conditionalOne_toRat _ _ (den low) (den high) pairPos]
  unfold conditionedOne
  rw [groupMass, ite_eq_left inside]
  rfl

theorem recoverProfile_probabilities (x : RePolymatrix.Instance) (p : Profile) (ε : Rat)
    (mixed : checkMixedProfile (buildGame x.val) p = true)
    (supported : (buildGame x.val).WellSupported ε p.toRat)
    (small : ε < lowerMass (sideSize x.val) / 3) :
    ∀ r ∈ recoverProfile (x.val, p), Rational.probability r = true := by
  intro r member
  obtain ⟨i, read⟩ := List.mem_iff_getElem?.mp member
  have hi : i < x.val.game.players.length := by
    simpa using (List.getElem?_eq_some_iff.mp read).choose
  have value : probabilityAt (recoverProfile (x.val, p)) i = r := by simp [probabilityAt, read]
  rw [← value]
  apply (Rational.probability_iff _).mpr
  exact ⟨(recoverProfile_value _ _ hi).symm ▸ conditionalOne_valid _ _,
    (recoverProfile_conditioned x p ε mixed supported small hi).symm ▸
      conditionedOne_unit x p.toRat ε (checkMixedProfile_sound _ _ mixed) supported small _ (side_rank_lt _ hi)⟩

end TFNP.RePolymatrixToReBimatrix
