import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Sampling bounds for the instants of the arithmetic program

We work in grid units. Nine evenly spaced sample points span less than
half a cell and each pair is separated by at least a twentieth of a
cell. A position is bad only in the last fortieth of a cell.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Sampling

def sample (base : Rat) (i : Fin 9) : Rat := base + ((i.val : Rat) + 1) / 20

def bad (t : Rat) : Prop := 39 / 40 < t - (⌊t⌋ : Rat)

private theorem delta {i j : Fin 9} (h : i < j) (base : Rat) :
    1 / 20 ≤ sample base j - sample base i ∧ sample base j - sample base i ≤ 2 / 5 := by
  have h1 : (i.val : Rat) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from h)
  have hi : (0 : Rat) ≤ i.val := by positivity
  have hj : (j.val : Rat) ≤ 8 := by exact_mod_cast (show j.val ≤ 8 by omega)
  dsimp [sample]
  constructor <;> linarith

theorem no_two_bad {base : Rat} {i j : Fin 9} (left : bad (sample base i)) (right : bad (sample base j)) :
    i = j := by
  suffices impossible : ∀ a b : Fin 9, a < b → bad (sample base a) → bad (sample base b) → False by
    rcases lt_trichotomy i j with h | h | h
    · exact (impossible i j h left right).elim
    · exact h
    · exact (impossible j i h right left).elim
  intro a b before aBad bBad
  have ⟨close, apart⟩ := delta before base
  have aUpper := Int.lt_floor_add_one (sample base a)
  have bUpper := Int.lt_floor_add_one (sample base b)
  have order : ⌊sample base a⌋ ≤ ⌊sample base b⌋ :=
    Int.floor_mono (by linarith)
  unfold bad at aBad bBad
  by_cases same : ⌊sample base a⌋ = ⌊sample base b⌋
  · rw [same] at aBad aUpper
    linarith
  · have floorGap : ((⌊sample base a⌋ : Int) : Rat) + 1 ≤ (⌊sample base b⌋ : Rat) := by
      exact_mod_cast (show ⌊sample base a⌋ + 1 ≤ ⌊sample base b⌋ by omega)
    linarith

theorem floor_span (base : Rat) (i : Fin 9) :
    ⌊sample base 0⌋ ≤ ⌊sample base i⌋ ∧ ⌊sample base i⌋ ≤ ⌊sample base 0⌋ + 1 := by
  by_cases first : i = 0
  · subst i
    omega
  have later : (0 : Fin 9) < i := Fin.pos_iff_ne_zero.mpr first
  have ⟨low, high⟩ := delta later base
  refine ⟨Int.floor_mono (by linarith), ?_⟩
  by_contra! tooFar
  have gap : ((⌊sample base 0⌋ : Int) : Rat) + 2 ≤ (⌊sample base i⌋ : Rat) := by
    exact_mod_cast (show ⌊sample base 0⌋ + 2 ≤ ⌊sample base i⌋ by omega)
  have ltNext := Int.lt_floor_add_one (sample base 0)
  have lower := Int.floor_le (sample base i)
  linarith

open Classical in
theorem at_least_seven_good (x y : Rat) :
    7 ≤ (Finset.univ.filter (fun i : Fin 9 => ¬ bad (sample x i) ∧ ¬ bad (sample y i))).card := by
  let badX := Finset.univ.filter (fun i : Fin 9 => bad (sample x i))
  let badY := Finset.univ.filter (fun i : Fin 9 => bad (sample y i))
  have small (base : Rat) : (Finset.univ.filter (fun i : Fin 9 => bad (sample base i))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact no_two_bad (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have cover : Finset.univ.filter (fun i : Fin 9 => ¬ bad (sample x i) ∧ ¬ bad (sample y i)) =
      Finset.univ \ (badX ∪ badY) := by
    ext i
    simp [badX, badY]
  rw [cover, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have both := Finset.card_union_le badX badY
  have bx := small x
  have by' := small y
  change badX.card ≤ 1 at bx
  change badY.card ≤ 1 at by'
  omega

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Sampling
