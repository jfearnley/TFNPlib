module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridStep

/-!
# Colors and vertex values in the interior staircase stencil

Every unit square has its lower-left corner at an integer grid point. A
square adjacent to the staircase uses its touching corner to assign a
positive displacement and an increasing height. The next layer separates
these squares from the decreasing background field.

## References

Hubáček and Yogev, §5 of [Hardness of Continuous Local Search](https://eccc.weizmann.ac.il/report/2016/063/revision/1/download/),
give the interior colors and the height assignment by touching corner.
-/

namespace TFNP.MeteredSubdivision

@[expose] public section

inductive StaircaseColor where
  | southwest | south | west | east | north
  deriving DecidableEq, Repr

def StaircaseColor.displacement : StaircaseColor → ℚ × ℚ
  | .southwest => (-1,-1)
  | .south => (0,-1)
  | .west => (-1,0)
  | .east => (1,0)
  | .north => (0,1)

def StaircaseColor.height (side : ℕ) (square : ℤ × ℤ) : StaircaseColor → ℚ
  | .east | .north => 2*(side : ℚ)+2+(square.1 : ℚ)+(square.2 : ℚ)
  | _ => 2*(side : ℚ)-(square.1 : ℚ)-(square.2 : ℚ)

def touchesTop (path : ℤ × ℤ → Bool) (square : ℤ × ℤ) : Bool := path (square.1+1,square.2)
def touchesBottom (path : ℤ × ℤ → Bool) (square : ℤ × ℤ) : Bool := path (square.1,square.2+1)

def eastToNorthTurn (path : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  path (p.1-1,p.2) && path p && path (p.1,p.2+1)

def northToEastTurn (path : ℤ × ℤ → Bool) (p : ℤ × ℤ) : Bool :=
  path (p.1,p.2-1) && path p && path (p.1+1,p.2)

def staircaseColor (path : ℤ × ℤ → Bool) (square : ℤ × ℤ) : StaircaseColor :=
  let (x,y) := square
  if touchesTop path (x,y) then .east
  else if touchesBottom path (x,y) then .north
  else if touchesTop path (x+1,y) || touchesTop path (x,y-1) then .south
  else if touchesBottom path (x-1,y) || touchesBottom path (x,y+1) then .west
  else if eastToNorthTurn path (x-1,y+2) then .west
  else if northToEastTurn path (x+2,y-1) then .south
  else .southwest

theorem staircaseColor_horizontal (row x y : ℤ) :
    staircaseColor (fun p => p.2 == row) (x,y) =
      if y = row then .east
      else if y+1 = row then .north
      else if y-1 = row then .south
      else if y+2 = row then .west else .southwest := by
  have noEastToNorth : eastToNorthTurn (fun p => p.2 == row) (x-1,y+2) = false := by
    simp only [eastToNorthTurn,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    omega
  have noNorthToEast : northToEastTurn (fun p => p.2 == row) (x+2,y-1) = false := by
    simp only [northToEastTurn,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    omega
  simp only [staircaseColor,touchesTop,touchesBottom,beq_iff_eq,Bool.or_eq_true,noEastToNorth,noNorthToEast,
    Bool.false_eq_true,↓reduceIte]
  by_cases on : y = row
  · simp [on]
  · by_cases below : y+1 = row
    · simp [on,below]
    · simp only [on,below,false_or]
      rw [show y+1+1 = y+2 by omega]

theorem staircaseColor_vertical (column x y : ℤ) :
    staircaseColor (fun p => p.1 == column) (x,y) =
      if x+1 = column then .east
      else if x = column then .north
      else if x+2 = column then .south
      else if x-1 = column then .west else .southwest := by
  have noEastToNorth : eastToNorthTurn (fun p => p.1 == column) (x-1,y+2) = false := by
    simp only [eastToNorthTurn,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    omega
  have noNorthToEast : northToEastTurn (fun p => p.1 == column) (x+2,y-1) = false := by
    simp only [northToEastTurn,Bool.and_eq_false_iff,beq_eq_false_iff_ne]
    omega
  simp only [staircaseColor,touchesTop,touchesBottom,beq_iff_eq,Bool.or_eq_true,noEastToNorth,noNorthToEast,
    Bool.false_eq_true,↓reduceIte]
  by_cases left : x+1 = column
  · simp [left]
  · by_cases on : x = column
    · simp [on]
    · simp only [left,on,or_false]
      rw [show x+1+1 = x+2 by omega]

theorem StaircaseColor.displacement_bound (color : StaircaseColor) :
    |color.displacement.1| ≤ 1 ∧ |color.displacement.2| ≤ 1 := by
  cases color <;> norm_num [displacement]

theorem StaircaseColor.height_bound (side : ℕ) (square : ℤ × ℤ) (color : StaircaseColor)
    (x : 0 ≤ square.1 ∧ square.1 ≤ side) (y : 0 ≤ square.2 ∧ square.2 ≤ side) :
    0 ≤ color.height side square ∧ color.height side square ≤ 4*(side : ℚ)+2 := by
  have x0 : 0 ≤ (square.1 : ℚ) := by exact_mod_cast x.1
  have x1 : (square.1 : ℚ) ≤ side := by exact_mod_cast x.2
  have y0 : 0 ≤ (square.2 : ℚ) := by exact_mod_cast y.1
  have y1 : (square.2 : ℚ) ≤ side := by exact_mod_cast y.2
  cases color <;> simp only [height] <;> constructor <;> linarith

end

end TFNP.MeteredSubdivision
