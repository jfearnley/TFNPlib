import TFNP.Reductions.LinearFixpointToEndOfLine.Lipschitz

/-!
# Signs of fixed-point displacement on a grid

The grid labeling uses the sign of the clamped update minus the point.
The forced signs on the two faces also satisfy the weak displacement
inequalities. Nearby samples covering both signs bound the residual.

## References

Etessami and Yannakakis, Proposition 2 and Theorem 24 of
[On the Complexity of Nash Equilibria and Other Fixed Points](https://homepages.inf.ed.ac.uk/kousha/nash_focs07_full_j_spec_issue_sub.pdf).
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

def samplePoint (mesh : Nat) (coordinates : List Nat) : List Rational :=
  coordinates.map fun k => (⟨Int.ofNat k, mesh⟩ : Rational).normalize

@[simp] theorem samplePoint_length (mesh : Nat) (coordinates : List Nat) :
    (samplePoint mesh coordinates).length = coordinates.length := List.length_map _

theorem samplePoint_valid (mesh : Nat) (coordinates : List Nat) :
    (samplePoint mesh coordinates).all Rational.valid = true := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
  exact Rational.normalize_valid _

def coordinateAt (coordinates : List Nat) (i : Nat) : Nat := coordinates[i]?.getD 0

theorem samplePoint_read (mesh : Nat) (coordinates : List Nat) (i : Nat) (hi : i < coordinates.length) :
    (read (samplePoint mesh coordinates) i).toRat = (coordinateAt coordinates i : Rat) / mesh := by
  simp only [samplePoint, RationalCircuit.read, coordinateAt, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, Rational.normalize_toRat]
  rw [Rational.toRat_eq_div]
  exact congrArg (fun a : Rat => a / mesh) (Int.cast_natCast _)

/-- A positive sign on the lower face and a negative sign on the upper face
are consistent with the clamped circuit. Inside the cube ties are positive. -/
def sampleSign (c : Circuit) (mesh : Nat) (coordinates : List Nat) (i : Nat) : Bool :=
  let k := coordinateAt coordinates i
  if k == 0 then true
  else if k == mesh then false
  else
    let p := samplePoint mesh coordinates
    (read p i).le (onOutput c (c.evaluate p) i)

private theorem output_unit (c : Circuit) (p : List Rational) (i : Nat) :
    (onOutput c (c.evaluate p) i).valid = true ∧
      0 ≤ (onOutput c (c.evaluate p) i).toRat ∧ (onOutput c (c.evaluate p) i).toRat ≤ 1 := by
  let q := read (c.evaluate p) (c.outputs[i]?.getD 0)
  have valid := c.evaluated_read_valid p (c.outputs[i]?.getD 0)
  have pos := ((Rational.valid_iff q).mp valid).1
  change (clamp q).valid = true ∧ 0 ≤ (clamp q).toRat ∧ (clamp q).toRat ≤ 1
  rw [clamp_eq pos]
  exact ⟨clamp_valid valid, le_max_left .., max_le (by decide) (min_le_left ..)⟩

theorem sampleSign_sound (c : Circuit) (mesh : Nat) (positive : 0 < mesh) (coordinates : List Nat)
    (i : Nat) (hi : i < coordinates.length) :
    let p := samplePoint mesh coordinates
    if sampleSign c mesh coordinates i then (read p i).toRat ≤ (onOutput c (c.evaluate p) i).toRat
    else (onOutput c (c.evaluate p) i).toRat ≤ (read p i).toRat := by
  let p := samplePoint mesh coordinates
  let out := onOutput c (c.evaluate p) i
  let k := coordinateAt coordinates i
  have value : (read p i).toRat = (k : Rat) / mesh := samplePoint_read mesh coordinates i hi
  have bound := output_unit c p i
  change (if (if k == 0 then true else if k == mesh then false else (read p i).le out) then
    (read p i).toRat ≤ out.toRat else out.toRat ≤ (read p i).toRat)
  by_cases zero : k = 0
  · simp only [beq_iff_eq, zero, ↓reduceIte, value, Nat.cast_zero, zero_div]
    exact bound.2.1
  · by_cases endFace : k = mesh
    · have den : (mesh : Rat) ≠ 0 := by exact_mod_cast positive.ne'
      simp only [beq_iff_eq, endFace, positive.ne', ↓reduceIte, value, div_self den]
      exact bound.2.2
    · have readValid : (read p i).valid = true := by
        have loc : i < p.length := (samplePoint_length mesh coordinates).symm ▸ hi
        simp only [RationalCircuit.read, List.getElem?_eq_getElem loc, Option.getD_some]
        exact List.all_eq_true.mp (samplePoint_valid mesh coordinates) _ (List.getElem_mem loc)
      simp only [beq_iff_eq, zero, endFace, ↓reduceIte]
      split <;> rename_i checked
      · exact (Rational.le_iff _ _ readValid bound.1).mp checked
      · exact (le_of_not_ge fun h => checked ((Rational.le_iff _ _ readValid bound.1).mpr h))

private theorem samples_close (mesh : Nat) (positive : 0 < mesh) (p q : List Nat)
    (i : Nat) (hp : i < p.length) (hq : i < q.length)
    (different : coordinateAt p i ≤ coordinateAt q i + 1 ∧ coordinateAt q i ≤ coordinateAt p i + 1) :
    |(read (samplePoint mesh p) i).toRat - (read (samplePoint mesh q) i).toRat| ≤ 1 / (mesh : Rat) := by
  have den : 0 < (mesh : Rat) := by exact_mod_cast positive
  rw [samplePoint_read mesh p i hp, samplePoint_read mesh q i hq, ← sub_div, abs_div, abs_of_pos den]
  apply div_le_div_of_nonneg_right _ den.le
  have l : (coordinateAt p i : Rat) ≤ (coordinateAt q i : Rat) + 1 := by exact_mod_cast different.1
  have r : (coordinateAt q i : Rat) ≤ (coordinateAt p i : Rat) + 1 := by exact_mod_cast different.2
  rw [abs_le]
  constructor <;> linarith

theorem sample_residual_le (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (square : c.inputs.length = c.outputs.length) (mesh : Nat) (positive : 0 < mesh)
    (p plus minus : List Nat) (wp : p.length = c.inputs.length) (wPlus : plus.length = c.inputs.length)
    (wMinus : minus.length = c.inputs.length)
    (nearPlus : ∀ j < c.inputs.length, coordinateAt p j ≤ coordinateAt plus j + 1 ∧
      coordinateAt plus j ≤ coordinateAt p j + 1)
    (nearMinus : ∀ j < c.inputs.length, coordinateAt p j ≤ coordinateAt minus j + 1 ∧
      coordinateAt minus j ≤ coordinateAt p j + 1)
    (i : Nat) (hi : i < c.outputs.length)
    (positiveSign : sampleSign c mesh plus i = true) (negativeSign : sampleSign c mesh minus i = false) :
    let point := samplePoint mesh p
    |(onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤
      ((2 : Rat)^c.lipschitzExponent + 1) / (mesh : Rat) := by
  have input : i < c.inputs.length := square.symm ▸ hi
  have plusSound := sampleSign_sound c mesh positive plus i (wPlus.symm ▸ input)
  have minusSound := sampleSign_sound c mesh positive minus i (wMinus.symm ▸ input)
  simp only [positiveSign, negativeSign, Bool.false_eq_true, ↓reduceIte] at plusSound minusSound
  have plusClose (j : Nat) (h : j < c.inputs.length) := samples_close mesh positive p plus j
    (wp.symm ▸ h) (wPlus.symm ▸ h) (nearPlus j h)
  have minusClose (j : Nat) (h : j < c.inputs.length) := samples_close mesh positive p minus j
    (wp.symm ▸ h) (wMinus.symm ▸ h) (nearMinus j h)
  have residual := c.clampedOutput_residual_le_of_signs valid linear square
    (samplePoint mesh p) (samplePoint mesh plus) (samplePoint mesh minus)
    ((samplePoint_length ..).trans wp) ((samplePoint_length ..).trans wPlus) ((samplePoint_length ..).trans wMinus)
    (samplePoint_valid ..) (samplePoint_valid ..) (samplePoint_valid ..)
    (1 / (mesh : Rat)) (by positivity) plusClose minusClose i hi plusSound minusSound
  simpa only [div_eq_mul_inv, one_mul] using residual

end TFNP.LinearFixpoint
