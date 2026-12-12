import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaEnvelope
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Backpropagation

/-!
# Using a mesa envelope to recover a witness from a quadratic

If every permitted perturbation of the circuit realizes a mesa
envelope with the same strong uphill axis at the input, the circuit
output has a common feasible descent direction. Backpropagation
rules out this situation at an accepted quadratic KKT point.
-/

namespace TFNP.QuadraticKKT.Mesa

open Backpropagation

private def wireDirection (axis : Fin 2) (positive : Bool) : Nat → Rat :=
  fun j => if j = axis.val then oriented positive 1 else 0

private theorem move_wire (x : Nat → Rat) (axis : Fin 2) (positive : Bool) (t : Rat) :
    move (fun i => x i.val) (axisDirection axis positive) t =
      fun i => trajectory x (wireDirection axis positive) t i.val := by
  funext i
  by_cases same : i = axis
  · subst i
    simp [move,trajectory,axisDirection,wireDirection]
  · have values : i.val ≠ axis.val := fun h => same (Fin.ext h)
    simp [move,trajectory,axisDirection,wireDirection,same,values]

private theorem wireDirection_feasible (x : Nat → Rat) (axis : Fin 2) (positive : Bool)
    (room : if positive then x axis.val < 1 else 0 < x axis.val) :
    FeasibleDirection x (wireDirection axis positive) := by
  intro i _
  by_cases same : i = axis.val
  · subst i
    cases positive <;> simp [wireDirection,oriented] at room ⊢ <;> exact room
  · simp [wireDirection,same]

private theorem moves_in_box (x : Point) (axis : Fin 2) (positive : Bool) (inside : InBox x)
    (room : if positive then x axis < 1 else 0 < x axis) :
    ∃ e > 0, ∀ t, 0 ≤ t → t ≤ e → InBox (move x (axisDirection axis positive) t) := by
  let e := if positive then 1-x axis else x axis
  have ePos : 0 < e := by cases positive <;> simp [e] at room ⊢ <;> linarith only [room]
  refine ⟨e,ePos,?_⟩
  intro t t0 tE i
  by_cases same : i = axis
  · subst i
    have limits := inside axis
    cases positive <;> simp only [e,move,axisDirection,oriented,Bool.false_eq_true,↓reduceIte,
      mul_neg,mul_one] at tE ⊢ <;> constructor <;> linarith only [t0,tE,limits.1,limits.2]
  · simpa [move,axisDirection,same] using inside i

/-- A common ascent direction for the perturbed mesa envelope gives
strict descent of the complementary circuit output. -/
theorem envelope_uniform_descent {ι : Type} (gates : List AffineGate) (radius mesh steepness : Rat)
    (x : Nat → Rat) (axis : Fin 2) (positive : Bool)
    (meshPos : 0 < mesh) (meshSmall : mesh ≤ 1) (steepnessPos : 0 < steepness)
    (scale : 6 ≤ steepness*mesh) (inside : InBox (fun i => x i.val))
    (room : if positive then x axis.val < 1 else 0 < x axis.val)
    (represents : ∀ gs : List (AffineGate × Rat), gs.map Prod.fst = gates →
      (∀ g ∈ gs, |g.2| ≤ radius) →
      ∃ (grid : Grid ι) (i : ι), i ∈ grid.cells ∧ grid.Regular mesh ∧
        distanceLE (fun j => x j.val) (grid.samples i).location (mesh/2) ∧
        11*mesh ≤ oriented positive ((grid.samples i).gradient axis) ∧
        ∀ y : Nat → Rat, InBox (fun j => y j.val) →
          runClipped gs 2 y (gates.length+1) = 1-grid.envelope mesh steepness (fun j => y j.val)) :
    ∃ d, FeasibleDirection x d ∧ UniformDescent gates radius x d := by
  refine ⟨wireDirection axis positive,wireDirection_feasible x axis positive room,?_⟩
  intro gs agrees bounded
  obtain ⟨grid,i,member,regular,close,rises,eq⟩ := represents gs agrees bounded
  obtain ⟨a,aPos,stays⟩ := moves_in_box (fun j => x j.val) axis positive inside room
  obtain ⟨b,bPos,gain⟩ := grid.envelope_local_increase mesh steepness meshPos meshSmall steepnessPos scale
    regular (fun j => x j.val) inside i member close axis positive rises
  refine ⟨min a b,lt_min aPos bPos,?_⟩
  intro t tPos small
  have inBox := stays t tPos.le (small.trans (min_le_left ..))
  have increases := gain t tPos.le (small.trans (min_le_right ..))
  rw [move_wire] at inBox increases
  rw [eq _ inBox,eq _ inside]
  have strict : 0 < t*(10*mesh) := by positivity
  linarith only [increases,strict]

end TFNP.QuadraticKKT.Mesa
