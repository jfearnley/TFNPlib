import TFNP.Reductions.LinearFixpointToEndOfLine.Sampling
import TFNP.Reductions.LinearFixpointToEndOfLine.DisplacementColor
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSperner

/-!
# From a fully colored simplex to a sampled approximate fixed point

Divide the simplex weights by the mesh denominator and clip them into
the circuit's cube. A small contraction of the clamped image makes the
displacement coloring valid on the upper face. The contraction adds
one mesh unit to the residual estimate.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt
open scoped BigOperators

def gridCoordinates {n : Nat} (mesh : Nat) (vertex : Fin n → Int) : List Nat :=
  List.ofFn fun i => min mesh (Kuhn.weight vertex i).toNat

def kuhnCoordinates {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) : List Nat :=
  gridCoordinates mesh (s.vertex k)

@[simp] theorem kuhnCoordinates_length {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) :
    (kuhnCoordinates mesh s k).length = n := List.length_ofFn

theorem kuhnCoordinates_at {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) (i : Fin n) :
    coordinateAt (kuhnCoordinates mesh s k) i.val = min mesh (Kuhn.weight (s.vertex k) i).toNat := by
  have hi : i.val < (kuhnCoordinates mesh s k).length := by simpa only [kuhnCoordinates_length] using i.isLt
  unfold coordinateAt
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [kuhnCoordinates, gridCoordinates, List.getElem_ofFn]

def kuhnPoint {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) : List Rational :=
  samplePoint mesh (kuhnCoordinates mesh s k)

def gridImage {n : Nat} (c : Circuit) (mesh : Nat) (vertex : Fin n → Int) (i : Fin n) : Rat :=
  (onOutput c (c.evaluate (samplePoint mesh (gridCoordinates mesh vertex))) i.val).toRat

def kuhnImage {n : Nat} (c : Circuit) (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) (i : Fin n) : Rat :=
  gridImage c mesh (s.vertex k) i

def gridRawPoint {n : Nat} (mesh : Nat) (vertex : Fin n → Int) (i : Fin n) : Rat :=
  (Kuhn.weight vertex i : Rat) / (mesh : Rat)

def kuhnRawPoint {n : Nat} (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) (i : Fin n) : Rat :=
  gridRawPoint mesh (s.vertex k) i

def gridColor {n : Nat} (c : Circuit) (mesh : Nat) (vertex : Fin n → Int) : Fin (n+1) :=
  Kuhn.displacementColor (gridRawPoint mesh vertex)
    (fun i => (1 - 1 / (mesh : Rat)) * gridImage c mesh vertex i)

def kuhnColor {n : Nat} (c : Circuit) (mesh : Nat) (s : Kuhn.Simplex n) (k : Fin (n+1)) : Fin (n+1) :=
  s.labels (gridColor c mesh) k

private theorem weightNonnegative {n : Nat} {side : Int} {s : Kuhn.Simplex n} (domain : s.InChamber side)
    (k : Fin (n+1)) (i : Fin n) : 0 ≤ Kuhn.weight (s.vertex k) i :=
  Kuhn.weight_nonnegative _ ((Kuhn.Simplex.inChamber_iff side s).mp domain k) i

theorem one_mesh_distance {n : Nat} {side : Int} {s : Kuhn.Simplex n} (domain : s.InChamber side)
    (mesh : Nat) (positive : 0 < mesh) (a b : Fin (n+1)) (i : Fin n) :
    |(read (kuhnPoint mesh s a) i.val).toRat - (read (kuhnPoint mesh s b) i.val).toRat| ≤
      1 / (mesh : Rat) := by
  let x := Kuhn.weight (s.vertex a) i
  let y := Kuhn.weight (s.vertex b) i
  have xNonnegative : 0 ≤ x := weightNonnegative domain a i
  have yNonnegative : 0 ≤ y := weightNonnegative domain b i
  obtain ⟨lower, upper⟩ := abs_le.mp (s.weight_distance a b i)
  have upperNat : x.toNat ≤ y.toNat+1 ∧ y.toNat ≤ x.toNat+1 := by
    change -1 ≤ x-y at lower
    change x-y ≤ 1 at upper
    omega
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  change |(read (samplePoint mesh (kuhnCoordinates mesh s a)) i.val).toRat -
      (read (samplePoint mesh (kuhnCoordinates mesh s b)) i.val).toRat| ≤ _
  rw [samplePoint_read _ _ _ (by simpa only [kuhnCoordinates_length] using i.isLt),
    samplePoint_read _ _ _ (by simpa only [kuhnCoordinates_length] using i.isLt),
    kuhnCoordinates_at, kuhnCoordinates_at, ← sub_div, abs_div, abs_of_pos den]
  apply div_le_div_of_nonneg_right _ den.le
  change |((min mesh x.toNat : Nat) : Rat) - ((min mesh y.toNat : Nat) : Rat)| ≤ 1
  have h₁ : min mesh x.toNat ≤ min mesh y.toNat + 1 := by omega
  have h₂ : min mesh y.toNat ≤ min mesh x.toNat + 1 := by omega
  have hx : ((min mesh x.toNat : Nat) : Rat) ≤ ((min mesh y.toNat : Nat) : Rat)+1 := by exact_mod_cast h₁
  have hy : ((min mesh y.toNat : Nat) : Rat) ≤ ((min mesh x.toNat : Nat) : Rat)+1 := by exact_mod_cast h₂
  rw [abs_le]
  constructor <;> linarith

private theorem gridImage_unit {n : Nat} (c : Circuit) (mesh : Nat) (vertex : Fin n → Int)
    (i : Fin n) : 0 ≤ gridImage c mesh vertex i ∧ gridImage c mesh vertex i ≤ 1 := by
  let sample := samplePoint mesh (gridCoordinates mesh vertex)
  let q := read (c.evaluate sample) (c.outputs[i.val]?.getD 0)
  have valid := c.evaluated_read_valid sample (c.outputs[i.val]?.getD 0)
  have pos := ((Rational.valid_iff q).mp valid).1
  change 0 ≤ (clamp q).toRat ∧ (clamp q).toRat ≤ 1
  rw [clamp_eq pos]
  exact ⟨le_max_left .., max_le (by decide) (min_le_left ..)⟩

/-- Displacement colors obey the ordered simplex's boundary rules. -/
theorem gridColor_isSperner {n : Nat} (dimension : 0 < n) (c : Circuit) (mesh : Nat)
    (positive : 0 < mesh) : Kuhn.IsSperner ((n : Int) * mesh) (gridColor (n := n) c mesh) := by
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  have oneLe : (1 : Rat) ≤ mesh := by exact_mod_cast positive
  have scaleNonnegative : 0 ≤ (1 : Rat) - 1 / mesh := by
    exact sub_nonneg.mpr ((div_le_iff₀ den).mpr (by simpa only [one_mul] using oneLe))
  have scaleSmall : (1 : Rat) - 1 / mesh < 1 := sub_lt_self _ (div_pos (by decide) den)
  constructor
  · intro vertex _ colored
    have mass := Kuhn.contracted_mass dimension (gridImage c mesh vertex)
      (fun i => (gridImage_unit c mesh vertex i).2) _ scaleNonnegative scaleSmall
    have below := Kuhn.displacementColor_zero_interior _ _ _ mass colored
    change (∑ i, (Kuhn.weight vertex i : Rat) / (mesh : Rat)) < (n : Rat) at below
    rw [← Finset.sum_div, ← Int.cast_sum] at below
    have integral := (div_lt_iff₀ den).mp below
    exact_mod_cast integral
  · intro vertex _ i colored
    have nonnegative := mul_nonneg scaleNonnegative (gridImage_unit c mesh vertex i).1
    have interior := Kuhn.displacementColor_coordinate_interior _ _ i nonnegative colored
    change 0 < (Kuhn.weight vertex i : Rat) / (mesh : Rat) at interior
    have intrinsic := (lt_div_iff₀ den).mp interior
    rw [zero_mul] at intrinsic
    exact_mod_cast intrinsic

theorem clamped_weight_signs {n : Nat} {side : Int} {s : Kuhn.Simplex n} (domain : s.InChamber side)
    (c : Circuit) (mesh : Nat) (positive : 0 < mesh) (k : Fin (n+1)) (i : Fin n) :
    (kuhnColor c mesh s k = 0 →
      (read (kuhnPoint mesh s k) i.val).toRat ≤ kuhnImage c mesh s k i) ∧
    (kuhnColor c mesh s k = i.rev.succ →
      kuhnImage c mesh s k i ≤ (read (kuhnPoint mesh s k) i.val).toRat + 1 / (mesh : Rat)) := by
  let w := Kuhn.weight (s.vertex k) i
  have hw : 0 ≤ w := weightNonnegative domain k i
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  have invNonnegative : 0 ≤ (1 : Rat) / mesh := div_nonneg (by decide) den.le
  let image := kuhnImage c mesh s k i
  have imageBounds : 0 ≤ image ∧ image ≤ 1 := gridImage_unit c mesh (s.vertex k) i
  obtain ⟨imageLow, imageHigh⟩ := imageBounds
  have sample :
      (read (kuhnPoint mesh s k) i.val).toRat = ((min mesh w.toNat : Nat) : Rat) / (mesh : Rat) := by
    rw [kuhnPoint, samplePoint_read _ _ _ (by simpa only [kuhnCoordinates_length] using i.isLt), kuhnCoordinates_at]
  have raw : gridRawPoint mesh (s.vertex k) i = (w.toNat : Rat) / (mesh : Rat) := by
    change (w : Rat) / (mesh : Rat) = _
    have cast : (w : Rat) = (w.toNat : Rat) := by
      exact_mod_cast (Int.toNat_of_nonneg hw).symm
    rw [cast]
  constructor
  · intro labeled
    have sign := (Kuhn.displacementColor_zero _ _).mp labeled i
    rw [raw] at sign
    rw [sample]
    calc
      _ ≤ (w.toNat : Rat) / (mesh : Rat) := by
        apply div_le_div_of_nonneg_right _ den.le
        exact_mod_cast Nat.min_le_right mesh w.toNat
      _ ≤ (1 - 1 / (mesh : Rat)) * image := sign
      _ ≤ image := by
        have h := mul_nonneg invNonnegative imageLow
        linarith
  · intro labeled
    have sign := Kuhn.displacementColor_coordinate _ _ i labeled
    change image ≤ (read (kuhnPoint mesh s k) i.val).toRat + 1 / (mesh : Rat)
    rw [raw] at sign
    rw [sample]
    by_cases inside : w.toNat ≤ mesh
    · rw [Nat.min_eq_right inside]
      have allowance := mul_le_mul_of_nonneg_left imageHigh invNonnegative
      change (1 - 1 / (mesh : Rat)) * image < (w.toNat : Rat) / mesh at sign
      linarith
    · rw [Nat.min_eq_left (le_of_lt (lt_of_not_ge inside)), div_self den.ne']
      linarith

/-- A fully colored simplex gives an approximate fixed point at any one
of its vertices, after clipping into the circuit's cube. -/
theorem kuhnColor_residual {n : Nat} {side : Int} {s : Kuhn.Simplex n} (domain : s.InChamber side)
    (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (square : c.inputs.length = c.outputs.length) (dimension : c.inputs.length = n)
    (mesh : Nat) (positive : 0 < mesh) (a : Fin (n+1))
    (fully : Function.Surjective (kuhnColor c mesh s)) (i : Nat) (hi : i < c.outputs.length) :
    let point := kuhnPoint mesh s a
    |(onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤
      ((2 : Rat)^c.lipschitzExponent + 2) / (mesh : Rat) := by
  let j : Fin n := ⟨i, dimension ▸ square.symm ▸ hi⟩
  obtain ⟨plus, plusColor⟩ := fully 0
  obtain ⟨minus, minusColor⟩ := fully j.rev.succ
  have plusSign := (clamped_weight_signs domain c mesh positive plus j).1 plusColor
  have minusSign := (clamped_weight_signs domain c mesh positive minus j).2 minusColor
  have pointWidth (k : Fin (n+1)) : (kuhnPoint mesh s k).length = c.inputs.length := by
    simp [kuhnPoint, dimension]
  have pointValid (k : Fin (n+1)) : (kuhnPoint mesh s k).all Rational.valid = true :=
    samplePoint_valid _ _
  have close (k : Fin (n+1)) (l : Nat) (hl : l < c.inputs.length) :
      |(read (kuhnPoint mesh s a) l).toRat - (read (kuhnPoint mesh s k) l).toRat| ≤ 1 / (mesh : Rat) :=
    one_mesh_distance domain mesh positive a k ⟨l, dimension ▸ hl⟩
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  have invNonnegative : 0 ≤ (1 : Rat) / mesh := div_nonneg (by decide) den.le
  have result := c.clampedOutput_residual_le_of_slack_signs valid linear square
    (kuhnPoint mesh s a) (kuhnPoint mesh s plus) (kuhnPoint mesh s minus)
    (pointWidth a) (pointWidth plus) (pointWidth minus)
    (pointValid a) (pointValid plus) (pointValid minus)
    (1 / (mesh : Rat)) invNonnegative (close plus) (close minus)
    (1 / (mesh : Rat)) invNonnegative i hi plusSign minusSign
  refine result.trans ?_
  ring_nf
  rfl

end TFNP.LinearFixpoint
