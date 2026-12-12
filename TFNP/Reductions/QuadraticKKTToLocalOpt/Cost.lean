import TFNP.Problems.QuadraticKKT.Objective
import TFNP.Reductions.QuadraticKKTToLinearFixpoint.Circuit
import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram

/-!
# Exact unsigned costs for the quadratic grid search

One positive common denominator scales all objectives by the same factor.
Integer costs also add a fixed shift, so their usual unsigned order gives
the exact order of rational objective values on the grid.
-/

namespace TFNP.QuadraticKKT.GridSearch

open PTime.Encoding LinearFixpoint RationalCircuit LinearSystem

structure WeightedTerm where
  left : Nat
  right : Nat
  weight : Int
  deriving BinaryEncoding

structure Grid where
  width : List Unit
  mesh : Nat
  linear : List Int
  terms : List WeightedTerm
  deriving BinaryEncoding

def coefficients (g : Instance) : List Rational :=
  g.linear ++ g.quadratic.map Monomial.coefficient

def scaleWeight (common : Nat) (q : Rational) : Int :=
  q.numerator * ((common / q.denominator : Nat) : Int)

def makeGrid (g : Instance) : Grid :=
  let ticks := meshTicks (descentCircuit g)
  let mesh := powerFor (2, ticks)
  let common := denominatorProduct (coefficients g)
  ⟨() :: ticks, mesh,
    g.linear.map (fun q => (mesh : Int) * scaleWeight common q),
    g.quadratic.map fun t => ⟨t.left, t.right, scaleWeight common t.coefficient⟩⟩

def weightedLinear : List Int → (Nat → Nat) → Int
  | [], _ => 0
  | a :: as, p => a * ((p 0 : Nat) : Int) + weightedLinear as (fun j => p (j+1))

def Grid.value (g : Grid) (p : Nat → Nat) : Int :=
  weightedLinear g.linear p +
    (g.terms.map fun t => t.weight * ((p t.left : Nat) : Int) * ((p t.right : Nat) : Int)).sum

def Grid.shift (g : Grid) : Nat :=
  ((g.linear.map Int.natAbs).sum) * g.mesh +
    ((g.terms.map fun t => t.weight.natAbs).sum) * (g.mesh * g.mesh)

def Grid.cost (g : Grid) (p : List Nat) : Nat :=
  ((g.shift : Int) + g.value (coordinateAt p)).toNat

def Grid.costWidth (g : Grid) : List Unit := magnitudeWidth (2 * g.shift)

theorem makeGrid_mesh (g : Instance) : (makeGrid g).mesh = gridMesh (descentCircuit g) := by
  change powerFor (2, meshTicks (descentCircuit g)) = gridMesh (descentCircuit g)
  rw [powerFor_eq, meshTicks_length, gridMesh]

theorem makeGrid_width (g : Instance) : (makeGrid g).width.length = gridExponent (descentCircuit g) + 1 := by
  simp [makeGrid, meshTicks_length]

theorem makeGrid_dimension (g : Instance) : (makeGrid g).linear.length = g.linear.length := by
  simp [makeGrid]

theorem Grid.mesh_lt_capacity (g : Instance) :
    (makeGrid g).mesh < 2 ^ (makeGrid g).width.length := by
  rw [makeGrid_mesh, makeGrid_width, gridMesh, pow_succ]
  have := Nat.two_pow_pos (gridExponent (descentCircuit g))
  omega

private theorem denominator_dvd (qs : List Rational) {q : Rational} (h : q ∈ qs) :
    q.denominator ∣ denominatorProduct qs := by
  induction qs with
  | nil => simp at h
  | cons r rest ih =>
    change q.denominator ∣ r.denominator * denominatorProduct rest
    rcases List.mem_cons.mp h with rfl | later
    · exact dvd_mul_right _ _
    · exact (ih later).trans (dvd_mul_left ..)

theorem coefficients_valid (g : Instance) (valid : g.valid = true) :
    ∀ q ∈ coefficients g, q.valid = true := by
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true] at valid
  intro q member
  rcases List.mem_append.mp member with linear | quadratic
  · exact valid.1 q linear
  · obtain ⟨term, present, rfl⟩ := List.mem_map.mp quadratic
    exact (valid.2 term present).2

private theorem scaleWeight_value (common : Nat) (q : Rational)
    (positive : 0 < q.denominator) (divides : q.denominator ∣ common) :
    (scaleWeight common q : Rat) = (common : Rat) * q.toRat := by
  have den : (q.denominator : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  have factor : ((common / q.denominator : Nat) : Rat) * q.denominator = (common : Rat) := by
    exact_mod_cast Nat.div_mul_cancel divides
  rw [Rational.toRat_eq_div, ← mul_div_assoc]
  apply (eq_div_iff den).mpr
  unfold scaleWeight
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc, factor]
  ring

private theorem coefficient_value (g : Instance) (valid : g.valid = true) {q : Rational}
    (member : q ∈ coefficients g) :
    (scaleWeight (denominatorProduct (coefficients g)) q : Rat) =
      (denominatorProduct (coefficients g) : Rat) * q.toRat :=
  scaleWeight_value _ q ((Rational.valid_iff q).mp (coefficients_valid g valid q member)).1
    (denominator_dvd _ member)

private theorem weightedLinear_value (common mesh : Nat) (positive : 0 < mesh)
    (cs : List Rational) (p : Nat → Nat)
    (scaled : ∀ q ∈ cs, (scaleWeight common q : Rat) = (common : Rat) * q.toRat) :
    (weightedLinear (cs.map fun q => (mesh : Int) * scaleWeight common q) p : Rat) =
      ((common : Rat) * (mesh : Rat)^2) * linearObjective cs (fun i => (p i : Rat) / mesh) := by
  induction cs generalizing p with
  | nil => simp [weightedLinear, linearObjective]
  | cons q cs ih =>
    simp only [List.map_cons, weightedLinear, linearObjective, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, scaled q List.mem_cons_self]
    rw [ih _ (fun a ha => scaled a (List.mem_cons_of_mem _ ha))]
    have den : (mesh : Rat) ≠ 0 := by exact_mod_cast positive.ne'
    field_simp

theorem makeGrid_value (g : Instance) (valid : g.valid = true) (p : Nat → Nat) :
    let m := (makeGrid g).mesh
    let common := denominatorProduct (coefficients g)
    ((makeGrid g).value p : Rat) =
      ((common : Rat) * (m : Rat)^2) * g.objective (fun i => (p i : Rat) / m) := by
  let m := (makeGrid g).mesh
  let common := denominatorProduct (coefficients g)
  have positive : 0 < m := by rw [show m = (makeGrid g).mesh from rfl, makeGrid_mesh]; exact gridMesh_positive _
  have den : (m : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  have weighted (q : Rational) (h : q ∈ g.linear) :
      (scaleWeight common q : Rat) = (common : Rat) * q.toRat :=
    coefficient_value g valid (List.mem_append_left _ h)
  have quad (t : Monomial) (h : t ∈ g.quadratic) :
      ((scaleWeight common t.coefficient * ((p t.left : Nat) : Int) * ((p t.right : Nat) : Int) : Int) : Rat) =
        ((common : Rat) * (m : Rat)^2) *
          (t.coefficient.toRat * ((p t.left : Rat) / m) * ((p t.right : Rat) / m)) := by
    have member : t.coefficient ∈ coefficients g :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, h, rfl⟩)
    push_cast
    have coeff : (scaleWeight common t.coefficient : Rat) = (common : Rat) * t.coefficient.toRat :=
      coefficient_value g valid member
    rw [coeff]
    field_simp
  have linear : (makeGrid g).linear =
      g.linear.map (fun q => (m : Int) * scaleWeight common q) := rfl
  have terms : (makeGrid g).terms =
      g.quadratic.map (fun t => ⟨t.left, t.right, scaleWeight common t.coefficient⟩) := rfl
  simp only [Grid.value, linear, terms, List.map_map, Function.comp_def, Int.cast_add]
  rw [weightedLinear_value common m positive g.linear p weighted]
  push_cast
  simp only [List.map_map, Function.comp_def]
  rw [List.map_congr_left quad, List.sum_map_mul_left]
  change _ = ((common : Rat) * (m : Rat)^2) * g.objective (fun i => (p i : Rat) / m)
  unfold Instance.objective
  ring

private theorem linear_bound (ws : List Int) (p : Nat → Nat) (mesh : Nat) (h : ∀ i, p i ≤ mesh) :
    |weightedLinear ws p| ≤ (((ws.map Int.natAbs).sum : Int)) * (mesh : Int) := by
  induction ws generalizing p with
  | nil => simp [weightedLinear]
  | cons w rest ih =>
    have head : |w * ((p 0 : Nat) : Int)| ≤ ((w.natAbs : Int)) * (mesh : Int) := by
      rw [abs_mul, Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h 0) (abs_nonneg _)
    simp only [weightedLinear, List.map_cons, List.sum_cons, Int.natCast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add head (ih _ (fun i => h (i+1))))

private theorem term_bound (ts : List WeightedTerm) (p : Nat → Nat) (mesh : Nat) (h : ∀ i, p i ≤ mesh) :
    |(ts.map fun t => t.weight * ((p t.left : Nat) : Int) * ((p t.right : Nat) : Int)).sum| ≤
      (((ts.map fun t => t.weight.natAbs).sum : Nat) : Int) * ((mesh : Int) * (mesh : Int)) := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    have product : (((p t.left : Nat) : Int)) * ((p t.right : Nat) : Int) ≤ (mesh : Int) * (mesh : Int) := by
      exact_mod_cast Nat.mul_le_mul (h t.left) (h t.right)
    have head : |t.weight * ((p t.left : Nat) : Int) * ((p t.right : Nat) : Int)| ≤
        (t.weight.natAbs : Int) * ((mesh : Int) * (mesh : Int)) := by
      rw [mul_assoc, abs_mul, Int.natCast_natAbs, abs_of_nonneg (by positivity :
        0 ≤ ((p t.left : Nat) : Int) * ((p t.right : Nat) : Int))]
      exact mul_le_mul_of_nonneg_left product (abs_nonneg _)
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add head ih)

private theorem Grid.value_bound (g : Grid) (p : Nat → Nat) (bounded : ∀ i, p i ≤ g.mesh) :
    |g.value p| ≤ (g.shift : Int) := by
  unfold Grid.value Grid.shift
  rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  exact (abs_add_le ..).trans
    (add_le_add (linear_bound g.linear p g.mesh bounded) (term_bound g.terms p g.mesh bounded))

theorem coordinates_bounded (p : List Nat) (m : Nat) (h : ∀ k ∈ p, k ≤ m) (i : Nat) :
    coordinateAt p i ≤ m := by
  unfold coordinateAt
  cases eq : p[i]? with
  | none => simp
  | some k => simpa using h k (List.mem_of_getElem? eq)

theorem Grid.cost_value (g : Grid) (p : List Nat) (bounded : ∀ k ∈ p, k ≤ g.mesh) :
    ((g.cost p : Nat) : Int) = (g.shift : Int) + g.value (coordinateAt p) := by
  have h := (abs_le.mp (g.value_bound _ (coordinates_bounded p g.mesh bounded))).1
  exact Int.toNat_of_nonneg (by omega)

theorem Grid.cost_fits (g : Grid) (p : List Nat) (bounded : ∀ k ∈ p, k ≤ g.mesh) :
    g.cost p < 2 ^ g.costWidth.length := by
  have h := (abs_le.mp (g.value_bound _ (coordinates_bounded p g.mesh bounded))).2
  have eval := g.cost_value p bounded
  apply Nat.lt_of_le_of_lt _ (magnitudeWidth_spec _)
  omega

theorem cost_le_iff (g : Instance) (valid : g.valid = true) (p q : List Nat)
    (hp : ∀ k ∈ p, k ≤ (makeGrid g).mesh) (hq : ∀ k ∈ q, k ≤ (makeGrid g).mesh) :
    (makeGrid g).cost p ≤ (makeGrid g).cost q ↔
      g.objective (fun i => (coordinateAt p i : Rat) / (makeGrid g).mesh) ≤
        g.objective (fun i => (coordinateAt q i : Rat) / (makeGrid g).mesh) := by
  let grid := makeGrid g
  have common := denominatorProduct_pos (coefficients g) (coefficients_valid g valid)
  have mesh : 0 < grid.mesh := by change 0 < (makeGrid g).mesh; rw [makeGrid_mesh]; exact gridMesh_positive _
  have factor : 0 < (denominatorProduct (coefficients g) : Rat) * (grid.mesh : Rat)^2 :=
    mul_pos (by exact_mod_cast common) (pow_pos (by exact_mod_cast mesh) _)
  have order : grid.cost p ≤ grid.cost q ↔ grid.value (coordinateAt p) ≤ grid.value (coordinateAt q) := by
    rw [← Int.ofNat_le, grid.cost_value p hp, grid.cost_value q hq, add_le_add_iff_left]
  change grid.cost p ≤ grid.cost q ↔ _
  rw [order, ← @Int.cast_le Rat]
  change ((makeGrid g).value (coordinateAt p) : Rat) ≤
    ((makeGrid g).value (coordinateAt q) : Rat) ↔ _
  rw [makeGrid_value g valid, makeGrid_value g valid]
  exact mul_le_mul_iff_right₀ factor

end TFNP.QuadraticKKT.GridSearch
