import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-!
# From Brouwer colors to Strong Sperner signs

Use the three displacement vectors `(-1,-1)`, `(1,0)`, and `(0,1)`.
Within each coarse square, bilinear interpolation computes an integral
numerator for the displacement at each refined point. A square containing
only two colors cannot provide both signs in both coordinates on a
sufficiently fine mesh.
-/

namespace TFNP.PlanarPath

open PTime.Encoding

inductive BrouwerColor where
  | negative
  | east
  | north
  deriving DecidableEq, Repr, BinaryEncoding

structure ColorWeights where
  negative : Int
  east : Int
  north : Int
  deriving DecidableEq, Repr, BinaryEncoding

def weightTarget (c : BrouwerColor) (w : Int) : ColorWeights :=
  match c with
  | .negative => ⟨w,0,0⟩
  | .east => ⟨0,w,0⟩
  | .north => ⟨0,0,w⟩

def ColorWeights.add (a b : ColorWeights) : ColorWeights :=
  ⟨a.negative+b.negative,a.east+b.east,a.north+b.north⟩

def ColorWeights.horizontal (a : ColorWeights) : Int := a.east-a.negative
def ColorWeights.vertical (a : ColorWeights) : Int := a.north-a.negative

def interpolate (m u v : Int) (a b c d : BrouwerColor) : ColorWeights :=
  ((weightTarget a ((m-u)*(m-v))).add (weightTarget b (u*(m-v)))).add
    ((weightTarget c ((m-u)*v)).add (weightTarget d (u*v)))

theorem interpolate_sum (m u v : Int) (a b c d : BrouwerColor) :
    let w := interpolate m u v a b c d
    w.negative+w.east+w.north = m*m := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [interpolate,ColorWeights.add,weightTarget] <;> ring

private theorem absent_negative {m u v : Int} {a b c d : BrouwerColor}
    (ha : a ≠ .negative) (hb : b ≠ .negative) (hc : c ≠ .negative) (hd : d ≠ .negative) :
    (interpolate m u v a b c d).negative = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [interpolate,ColorWeights.add,weightTarget]

private theorem absent_east {m u v : Int} {a b c d : BrouwerColor}
    (ha : a ≠ .east) (hb : b ≠ .east) (hc : c ≠ .east) (hd : d ≠ .east) :
    (interpolate m u v a b c d).east = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [interpolate,ColorWeights.add,weightTarget]

private theorem absent_north {m u v : Int} {a b c d : BrouwerColor}
    (ha : a ≠ .north) (hb : b ≠ .north) (hc : c ≠ .north) (hd : d ≠ .north) :
    (interpolate m u v a b c d).north = 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [interpolate,ColorWeights.add,weightTarget]

theorem allColors_of_small (m u v radius : Int) (a b c d : BrouwerColor)
    (small : 3*radius < m*m)
    (h : |(interpolate m u v a b c d).horizontal| ≤ radius)
    (z : |(interpolate m u v a b c d).vertical| ≤ radius) :
    ∀ color : BrouwerColor, color ∈ [a,b,c,d] := by
  let w := interpolate m u v a b c d
  have sum : w.negative+w.east+w.north = m*m := interpolate_sum ..
  simp only [ColorWeights.horizontal,ColorWeights.vertical,abs_le] at h z
  change -radius ≤ w.east-w.negative ∧ w.east-w.negative ≤ radius at h
  change -radius ≤ w.north-w.negative ∧ w.north-w.negative ≤ radius at z
  intro color
  by_contra missing
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at missing
  cases color
  · have zero : w.negative = 0 :=
      absent_negative (Ne.symm missing.1) (Ne.symm missing.2.1) (Ne.symm missing.2.2.1) (Ne.symm missing.2.2.2)
    omega
  · have zero : w.east = 0 :=
      absent_east (Ne.symm missing.1) (Ne.symm missing.2.1) (Ne.symm missing.2.2.1) (Ne.symm missing.2.2.2)
    omega
  · have zero : w.north = 0 :=
      absent_north (Ne.symm missing.1) (Ne.symm missing.2.1) (Ne.symm missing.2.2.1) (Ne.symm missing.2.2.2)
    omega

def ColorWeights.component (w : ColorWeights) (vertical : Bool) : Int :=
  if vertical then w.vertical else w.horizontal

def BrouwerColor.component (c : BrouwerColor) (vertical : Bool) : Int :=
  match c with
  | .negative => -1
  | .east => if vertical then 0 else 1
  | .north => if vertical then 1 else 0

private theorem component_add (axis : Bool) (a b : ColorWeights) :
    (a.add b).component axis = a.component axis + b.component axis := by
  cases axis <;> simp only [ColorWeights.component,ColorWeights.horizontal,ColorWeights.vertical,
    ColorWeights.add,↓reduceIte,Bool.false_eq_true] <;> ring

private theorem component_weight (axis : Bool) (c : BrouwerColor) (w : Int) :
    (weightTarget c w).component axis = w * c.component axis := by
  cases axis <;> cases c <;> simp [ColorWeights.component,ColorWeights.horizontal,ColorWeights.vertical,
    BrouwerColor.component,weightTarget]

private theorem component_limits (c : BrouwerColor) (axis : Bool) :
    -1 ≤ c.component axis ∧ c.component axis ≤ 1 := by
  cases c <;> cases axis <;> decide

private theorem abs_corner_difference (a b : BrouwerColor) (axis : Bool) :
    |a.component axis - b.component axis| ≤ 2 := by
  have ha := component_limits a axis
  have hb := component_limits b axis
  rw [abs_le]
  omega

private theorem weighted_difference_bound (m v : Int) (nonneg : 0 ≤ v) (inside : v ≤ m)
    (a b c d : BrouwerColor) (axis : Bool) :
    |(m-v) * (b.component axis-a.component axis) +
        v * (d.component axis-c.component axis)| ≤ 2*m := by
  have left := mul_le_mul_of_nonneg_left (abs_corner_difference b a axis) (show 0 ≤ m-v by omega)
  have right := mul_le_mul_of_nonneg_left (abs_corner_difference d c axis) nonneg
  have sum := abs_add_le ((m-v) * (b.component axis-a.component axis)) (v * (d.component axis-c.component axis))
  rw [abs_mul,abs_of_nonneg (show 0 ≤ m-v by omega),abs_mul,abs_of_nonneg nonneg] at sum
  omega

theorem interpolate_close (m u v u' v' : Int) (a b c d : BrouwerColor) (axis : Bool)
    (withinU : |u'-u| ≤ 1) (withinV : |v'-v| ≤ 1)
    (vLow : 0 ≤ v) (vHigh : v ≤ m) (uLow : 0 ≤ u') (uHigh : u' ≤ m) :
    |(interpolate m u' v' a b c d).component axis - (interpolate m u v a b c d).component axis|
      ≤ 4*m := by
  have first :
      (interpolate m u' v a b c d).component axis - (interpolate m u v a b c d).component axis =
        (u'-u) * ((m-v)*(b.component axis-a.component axis) + v*(d.component axis-c.component axis)) := by
    simp only [interpolate,component_add,component_weight]
    ring
  have second :
      (interpolate m u' v' a b c d).component axis - (interpolate m u' v a b c d).component axis =
        (v'-v) * ((m-u')*(c.component axis-a.component axis) + u'*(d.component axis-b.component axis)) := by
    simp only [interpolate,component_add,component_weight]
    ring
  let low := (interpolate m u v a b c d).component axis
  let middle := (interpolate m u' v a b c d).component axis
  let high := (interpolate m u' v' a b c d).component axis
  have h1 : |middle-low| ≤ 2*m := by
    rw [first,abs_mul]
    calc
      _ ≤ 1 * |(m-v)*(b.component axis-a.component axis) + v*(d.component axis-c.component axis)| :=
        mul_le_mul_of_nonneg_right withinU (abs_nonneg _)
      _ ≤ 2*m := by simpa using weighted_difference_bound m v vLow vHigh a b c d axis
  have h2 : |high-middle| ≤ 2*m := by
    rw [second,abs_mul]
    calc
      _ ≤ 1 * |(m-u')*(c.component axis-a.component axis) + u'*(d.component axis-b.component axis)| :=
        mul_le_mul_of_nonneg_right withinV (abs_nonneg _)
      _ ≤ 2*m := by simpa using weighted_difference_bound m u' uLow uHigh a c b d axis
  change |high-low| ≤ _
  rw [show high-low = (high-middle)+(middle-low) by ring]
  exact (abs_add_le _ _).trans (by omega)

ptime_compile interpolate

end TFNP.PlanarPath
