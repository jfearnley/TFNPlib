import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaNeighbor

/-!
# Local directional gain of a mesa

A lower bound on the slopes of the active faces gives a local
one-sided increase in the minimum of the five affine pieces.
Inactive faces have a positive gap at the starting point.
-/

namespace TFNP.QuadraticKKT.Mesa

open scoped BigOperators

def axisDirection (axis : Fin 2) (positive : Bool) : Point :=
  fun i => if i = axis then oriented positive 1 else 0

def move (x direction : Point) (step : Rat) : Point :=
  fun i => x i+step*direction i

def Sample.slope (s : Sample) (steepness : Rat) (direction : Point) : Face → Rat
  | .center => dot s.gradient direction
  | .side axis positive => dot s.gradient direction - steepness*oriented positive (direction axis)

theorem Sample.piece_move (s : Sample) (mesh steepness : Rat) (x d : Point) (t : Rat) (face : Face) :
    s.piece mesh steepness (move x d t) face = s.piece mesh steepness x face+t*s.slope steepness d face := by
  cases face with
  | center =>
    simp only [Sample.piece,Sample.plane,Sample.slope,move,dot,Fin.sum_univ_two]
    ring
  | side axis positive =>
    cases positive <;> simp only [Sample.piece,Sample.plane,Sample.slope,move,dot,Fin.sum_univ_two,
      oriented, Bool.false_eq_true, ↓reduceIte] <;> ring

private theorem dot_axisDirection (g : Point) (axis : Fin 2) (positive : Bool) :
    dot g (axisDirection axis positive) = oriented positive (g axis) := by
  unfold dot
  rw [Finset.sum_eq_single axis]
  · cases positive <;> simp [axisDirection,oriented]
  · intro j _ ne
    simp [axisDirection,ne]
  · simp

theorem Sample.slope_ge_of_other_face (s : Sample) (steepness : Rat) (axis : Fin 2)
    (positive : Bool) (face : Face) (steepnessNonneg : 0 ≤ steepness)
    (good : face ≠ .side axis positive) :
    oriented positive (s.gradient axis) ≤ s.slope steepness (axisDirection axis positive) face := by
  cases face with
  | center => exact (dot_axisDirection _ _ _).symm.le
  | side j sign =>
    change _ ≤ dot s.gradient (axisDirection axis positive) -
      steepness*oriented sign (axisDirection axis positive j)
    rw [dot_axisDirection]
    have signNonpos : oriented sign (axisDirection axis positive j) ≤ 0 := by
      by_cases same : j = axis
      · subst j
        cases sign <;> cases positive <;> simp_all [axisDirection,oriented]
      · cases sign <;> simp [axisDirection,same,oriented]
    linarith only [mul_nonpos_of_nonneg_of_nonpos steepnessNonneg signNonpos]

set_option maxHeartbeats 800000 in
theorem Sample.local_increase (s : Sample) (mesh steepness : Rat) (x d : Point) (rate : Rat)
    (slopes : ∀ face, s.piece mesh steepness x face = s.value mesh steepness x →
      rate ≤ s.slope steepness d face) :
    ∃ e > 0, ∀ t, 0 ≤ t → t ≤ e →
      s.value mesh steepness x+t*rate ≤ s.value mesh steepness (move x d t) := by
  classical
  let h := s.value mesh steepness x
  let radius (face : Face) := if s.piece mesh steepness x face = h then 1
    else (s.piece mesh steepness x face-h)/(|rate-s.slope steepness d face|+1)
  have positive (face : Face) : 0 < radius face := by
    by_cases active : s.piece mesh steepness x face = h
    · simp [radius,active]
    · dsimp only [radius]
      rw [ite_eq_right active]
      exact div_pos (sub_pos.mpr ((s.value_le_piece mesh steepness x face).lt_of_ne (Ne.symm active)))
        (by have := abs_nonneg (rate-s.slope steepness d face); linarith)
  let faces : Finset Face := Finset.univ
  have someFace : faces.Nonempty := ⟨.center, Finset.mem_univ _⟩
  let e := faces.inf' someFace radius
  refine ⟨e, (Finset.lt_inf'_iff _).mpr (fun f _ => positive f), ?_⟩
  intro t t0 tE
  apply s.le_value
  intro face
  rw [Sample.piece_move]
  by_cases active : s.piece mesh steepness x face = h
  · rw [active]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (slopes face active) t0) _
  · have bound : e ≤ radius face := Finset.inf'_le radius (show face ∈ faces from Finset.mem_univ _)
    have near := tE.trans bound
    dsimp only [radius] at near
    rw [ite_eq_right active] at near
    have denom : 0 < |rate-s.slope steepness d face|+1 := by have := abs_nonneg (rate-s.slope steepness d face); linarith
    have le := (le_div_iff₀ denom).mp near
    have upper : rate-s.slope steepness d face ≤ |rate-s.slope steepness d face|+1 := by linarith only [le_abs_self (rate-s.slope steepness d face)]
    have order := mul_le_mul_of_nonneg_left upper t0
    nlinarith only [show t*(rate-s.slope steepness d face) ≤ s.piece mesh steepness x face-h from order.trans le]

end TFNP.QuadraticKKT.Mesa
