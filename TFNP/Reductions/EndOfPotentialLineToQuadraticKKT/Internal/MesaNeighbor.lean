import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Mesa

/-!
# A mesa side facing uphill cannot win

The adjacent sample in the uphill direction has a larger intercept.
Comparing its five planes shows that it beats the facing side whenever
that side determines the value of its own mesa. This form of the
comparison covers both axes and both orientations.
-/

namespace TFNP.QuadraticKKT.Mesa

open scoped BigOperators

def Sample.Adjacent (s q : Sample) (mesh : Rat) (axis : Fin 2) (positive : Bool) : Prop :=
  ∀ i, q.location i-s.location i = if i = axis then oriented positive mesh else 0

def Sample.Compatible (s q : Sample) (mesh : Rat) : Prop :=
  distanceLE q.gradient s.gradient mesh ∧
    ∀ a b, |q.intercept a - s.intercept b -
      2*dot s.gradient (fun i => q.location i-s.location i)| ≤ mesh^2

private theorem dot_location_difference (s q : Sample) (mesh : Rat) (axis : Fin 2) (positive : Bool)
    (adjacent : s.Adjacent q mesh axis positive) :
    dot s.gradient (fun i => q.location i-s.location i) = mesh*oriented positive (s.gradient axis) := by
  unfold dot
  rw [Finset.sum_eq_single axis]
  · dsimp only
    rw [adjacent axis,ite_eq_left rfl]
    cases positive <;> simp [oriented] <;> ring
  · intro j _ h
    simp [adjacent j,h]
  · simp

private theorem adjacent_axis_sub (s q : Sample) (mesh : Rat) (axis : Fin 2) (positive : Bool)
    (adjacent : s.Adjacent q mesh axis positive) (x : Point) :
    oriented positive (x axis-q.location axis) = oriented positive (x axis-s.location axis)-mesh := by
  have h := adjacent axis
  rw [ite_eq_left rfl] at h
  cases positive <;> simp [oriented] at h ⊢ <;> linarith only [h]

private theorem plane_advantage (s q : Sample) (mesh : Rat) (axis : Fin 2) (positive : Bool)
    (meshPos : 0 < mesh) (adjacent : s.Adjacent q mesh axis positive)
    (compatible : s.Compatible q mesh) (rises : 10*mesh ≤ oriented positive (s.gradient axis))
    (x : Point) (inside : distanceLE x s.location mesh) (a b : Face) :
    5*mesh^2 ≤ q.plane x a - s.plane x b := by
  have close : distanceLE x q.location (2*mesh) := by
    intro i
    have delta : |q.location i-s.location i| ≤ mesh := by
      rw [adjacent]
      by_cases same : i = axis
      · simp [same, oriented_abs, abs_of_pos meshPos]
      · simp [same, meshPos.le]
    have triangle := abs_add_le (x i-s.location i) (-(q.location i-s.location i))
    rw [abs_neg,show x i-s.location i + -(q.location i-s.location i) = x i-q.location i by ring] at triangle
    linarith only [triangle,inside i,delta]
  have error := dot_abs_le (fun i => q.gradient i-s.gradient i) (fun i => x i-q.location i)
    mesh (2*mesh) compatible.1 close
  have step := (abs_le.mp (compatible.2 a b)).1
  have expansion :
      q.plane x a - s.plane x b =
        (q.intercept a - s.intercept b - 2*dot s.gradient (fun i => q.location i-s.location i)) +
        dot s.gradient (fun i => q.location i-s.location i) +
        dot (fun i => q.gradient i-s.gradient i) (fun i => x i-q.location i) := by
    simp only [Sample.plane,dot,Fin.sum_univ_two]
    ring
  rw [expansion,dot_location_difference s q mesh axis positive adjacent]
  rw [dot_location_difference s q mesh axis positive adjacent] at step
  have increase := mul_le_mul_of_nonneg_left rises meshPos.le
  nlinarith only [step,(abs_le.mp error).1,increase]

/-- If the gradient points strongly toward the neighboring sample, the
facing side of the current mesa cannot attain the upper envelope. -/
theorem Sample.side_loses_to_neighbor (s q : Sample) (mesh steepness : Rat)
    (axis : Fin 2) (positive : Bool) (meshPos : 0 < mesh) (steepnessPos : 0 < steepness)
    (adjacent : s.Adjacent q mesh axis positive) (compatible : s.Compatible q mesh)
    (intercepts : ∀ a b, |s.intercept a-s.intercept b| ≤ 2*mesh^2)
    (rises : 10*mesh ≤ oriented positive (s.gradient axis))
    (x : Point) (inside : distanceLE x s.location mesh)
    (active : s.piece mesh steepness x (.side axis positive) = s.value mesh steepness x) :
    s.value mesh steepness x < q.value mesh steepness x := by
  let u := oriented positive (x axis-s.location axis)
  let v := oriented positive (x axis-q.location axis)
  have next : v = u-mesh := adjacent_axis_sub s q mesh axis positive adjacent x
  have cost : steepness*(mesh/2-u) ≤ 2*mesh^2 := by
    have center := s.value_le_piece mesh steepness x .center
    rw [← active] at center
    have close := (abs_le.mp (intercepts (.side axis positive) .center)).1
    change s.plane x (.side axis positive) + steepness*(mesh/2-u) ≤ s.plane x .center at center
    unfold Sample.plane at center
    linarith only [center,close]
  apply q.lt_value
  intro face
  cases face with
  | center =>
    have gap := plane_advantage s q mesh axis positive meshPos adjacent compatible rises x inside
      .center (.side axis positive)
    rw [← active]
    change s.plane x (.side axis positive) + steepness*(mesh/2-u) < q.plane x .center
    nlinarith only [gap,cost,sq_pos_of_pos meshPos]
  | side j sign =>
    by_cases same : j = axis
    · subst j
      by_cases orientation : sign = positive
      · subst sign
        have gap := plane_advantage s q mesh axis positive meshPos adjacent compatible rises x inside
          (.side axis positive) (.side axis positive)
        rw [← active]
        change s.plane x (.side axis positive) + steepness*(mesh/2-u) <
          q.plane x (.side axis positive) + steepness*(mesh/2-v)
        rw [next]
        have extra := mul_nonneg steepnessPos.le meshPos.le
        nlinarith only [gap,extra,sq_pos_of_pos meshPos]
      · have other : sign = !positive := by cases sign <;> cases positive <;> simp_all
        subst sign
        have gap := plane_advantage s q mesh axis positive meshPos adjacent compatible rises x inside
          (.side axis (!positive)) (.side axis positive)
        rw [← active]
        change s.plane x (.side axis positive) + steepness*(mesh/2-u) <
          q.plane x (.side axis (!positive)) +
            steepness*(mesh/2-oriented (!positive) (x axis-q.location axis))
        rw [oriented_flip]
        change _ < q.plane x (.side axis (!positive)) + steepness*(mesh/2-(-v))
        rw [next]
        nlinarith only [gap,cost,sq_pos_of_pos meshPos]
    · have gap := plane_advantage s q mesh axis positive meshPos adjacent compatible rises x inside
        (.side j sign) (.side j sign)
      have coord : q.location j = s.location j := sub_eq_zero.mp (by simpa [same] using adjacent j)
      have compare := s.value_le_piece mesh steepness x (.side j sign)
      change s.value mesh steepness x ≤ s.plane x (.side j sign) +
        steepness*(mesh/2-oriented sign (x j-s.location j)) at compare
      change s.value mesh steepness x < q.plane x (.side j sign) +
        steepness*(mesh/2-oriented sign (x j-q.location j))
      rw [coord]
      nlinarith only [gap,compare,sq_pos_of_pos meshPos]

end TFNP.QuadraticKKT.Mesa
