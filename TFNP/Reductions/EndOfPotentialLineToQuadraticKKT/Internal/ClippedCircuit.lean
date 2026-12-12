import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.GatePenalty

/-!
# Slopes of truncated affine circuits

On any fixed assignment of clipping regions, each gate acts affinely.
The linear parts can be evaluated on a direction by the same forward
gate order. The backpropagation proof combines such region assignments
using one independent choice at each gate.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding

structure AffineGate where
  left : Nat
  right : Nat
  leftWeight : Rational
  rightWeight : Rational
  bias : Rational
  deriving BinaryEncoding

def AffineGate.linear (g : AffineGate) (x : Nat → Rat) : Rat :=
  g.leftWeight.toRat * x g.left + g.rightWeight.toRat * x g.right

def AffineGate.value (g : AffineGate) (x : Nat → Rat) (perturbation : Rat) : Rat :=
  g.linear x + g.bias.toRat + perturbation

inductive ClipRegion where
  | below
  | interior
  | above

def ClipRegion.Holds : ClipRegion → Rat → Prop
  | .below, a => a < 0
  | .interior, a => 0 < a ∧ a < 1
  | .above, a => 1 < a

def ClipRegion.slope : ClipRegion → Rat
  | .interior => 1
  | _ => 0

theorem ClipRegion.clip_step (region : ClipRegion) (a da step : Rat)
    (start : region.Holds a) (finish : region.Holds (a+step*da)) :
    clip (a+step*da) = clip a + step*(region.slope*da) := by
  cases region with
  | below =>
    change a < 0 at start
    change a+step*da < 0 at finish
    have low (b : Rat) (h : b ≤ 0) : clip b = 0 :=
      max_eq_left ((min_le_right 1 b).trans h)
    rw [low _ start.le, low _ finish.le]
    simp [ClipRegion.slope]
  | interior =>
    have aLo : 0 ≤ a := start.1.le
    have aHi : a ≤ 1 := start.2.le
    have bLo : 0 ≤ a+step*da := finish.1.le
    have bHi : a+step*da ≤ 1 := finish.2.le
    simp only [clip, min_eq_right aHi, min_eq_right bHi, max_eq_right aLo, max_eq_right bLo,
      ClipRegion.slope, one_mul]
  | above =>
    change 1 < a at start
    change 1 < a+step*da at finish
    simp only [clip, min_eq_left start.le, min_eq_left finish.le, max_eq_right zero_le_one,
      ClipRegion.slope, zero_mul, mul_zero, add_zero]

theorem AffineGate.clip_step (g : AffineGate) (region : ClipRegion) (x dx : Nat → Rat)
    (perturbation step : Rat) (before : region.Holds (g.value x perturbation))
    (after : region.Holds (g.value (fun i => x i + step*dx i) perturbation)) :
    clip (g.value (fun i => x i + step*dx i) perturbation) =
      clip (g.value x perturbation) + step*(region.slope*g.linear dx) := by
  have shift : g.value (fun i => x i + step*dx i) perturbation =
      g.value x perturbation + step*g.linear dx := by unfold AffineGate.value AffineGate.linear; ring
  rw [shift] at after ⊢
  exact region.clip_step _ _ _ before after

structure SlopeChoice where
  first : Rat
  second : Rat
  probability : Rat

def SlopeChoice.mean (s : SlopeChoice) : Rat :=
  s.probability*s.first + (1-s.probability)*s.second

structure SlopeStage where
  gate : AffineGate
  slopes : SlopeChoice

def blend (t : Rat) (a b : Nat → Rat) : Nat → Rat :=
  fun i => t*a i + (1-t)*b i

def enterSlope (g : AffineGate) (scale : Rat) (i : Nat) (x : Nat → Rat) : Nat → Rat :=
  Function.update x i (scale*g.linear x)

def meanSlope : List SlopeStage → Nat → (Nat → Rat) → (Nat → Rat)
  | [], _, x => x
  | s :: ss, i, x => meanSlope ss (i+1) (enterSlope s.gate s.slopes.mean i x)

/-- Allowed formal slopes of the circuit after choosing a region at
each gate. This relation is used in the proof of the reduction. -/
inductive BranchSlope : List SlopeStage → Nat → (Nat → Rat) → (Nat → Rat) → Prop
  | nil (i : Nat) (x : Nat → Rat) : BranchSlope [] i x x
  | first {s : SlopeStage} {ss : List SlopeStage} {i : Nat} {x y : Nat → Rat} :
    BranchSlope ss (i+1) (enterSlope s.gate s.slopes.first i x) y → BranchSlope (s :: ss) i x y
  | second {s : SlopeStage} {ss : List SlopeStage} {i : Nat} {x y : Nat → Rat} :
    BranchSlope ss (i+1) (enterSlope s.gate s.slopes.second i x) y → BranchSlope (s :: ss) i x y

private theorem enterSlope_blend (g : AffineGate) (scale t : Rat) (i : Nat) (x y : Nat → Rat) :
    enterSlope g scale i (blend t x y) = blend t (enterSlope g scale i x) (enterSlope g scale i y) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [enterSlope, blend, Function.update_self, AffineGate.linear]
    ring
  · simp [enterSlope, blend, Function.update_of_ne eq]

private theorem enterSlope_mean (g : AffineGate) (s : SlopeChoice) (i : Nat) (x : Nat → Rat) :
    enterSlope g s.mean i x = blend s.probability (enterSlope g s.first i x) (enterSlope g s.second i x) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [enterSlope, blend, Function.update_self, SlopeChoice.mean]
    ring
  · simp only [enterSlope, blend, Function.update_of_ne eq]
    ring

private theorem meanSlope_blend (ss : List SlopeStage) (i : Nat) (t : Rat) (x y : Nat → Rat) :
    meanSlope ss i (blend t x y) = blend t (meanSlope ss i x) (meanSlope ss i y) := by
  induction ss generalizing i x y with
  | nil => rfl
  | cons s ss ih =>
    simp only [meanSlope, enterSlope_blend, ih]

/-- Every interval bound shared by the region choices also bounds the
formal slope with each switch set to its mean. -/
theorem meanSlope_interval (ss : List SlopeStage) (i output : Nat) (x : Nat → Rat)
    (prob : ∀ s ∈ ss, 0 ≤ s.slopes.probability ∧ s.slopes.probability ≤ 1)
    (lo hi : Rat)
    (bounds : ∀ y, BranchSlope ss i x y → lo ≤ y output ∧ y output ≤ hi) :
    lo ≤ meanSlope ss i x output ∧ meanSlope ss i x output ≤ hi := by
  induction ss generalizing i x with
  | nil => exact bounds x (.nil i x)
  | cons s ss ih =>
    have p := prob s List.mem_cons_self
    have tail (a : SlopeStage) (ha : a ∈ ss) := prob a (List.mem_cons_of_mem _ ha)
    have first := ih (i+1) (enterSlope s.gate s.slopes.first i x) tail
      (fun y hy => bounds y (.first hy))
    have second := ih (i+1) (enterSlope s.gate s.slopes.second i x) tail
      (fun y hy => bounds y (.second hy))
    simp only [meanSlope, enterSlope_mean, meanSlope_blend, blend]
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left first.1 p.1,
        mul_le_mul_of_nonneg_left second.1 (sub_nonneg.mpr p.2)]
    · nlinarith only [mul_le_mul_of_nonneg_left first.2 p.1,
        mul_le_mul_of_nonneg_left second.2 (sub_nonneg.mpr p.2)]

theorem meanSlope_lt (ss : List SlopeStage) (i output : Nat) (x : Nat → Rat)
    (prob : ∀ s ∈ ss, 0 ≤ s.slopes.probability ∧ s.slopes.probability ≤ 1)
    (upper : Rat) (bound : ∀ y, BranchSlope ss i x y → y output < upper) :
    meanSlope ss i x output < upper := by
  induction ss generalizing i x with
  | nil => exact bound x (.nil i x)
  | cons s ss ih =>
    have p := prob s List.mem_cons_self
    have tail (a : SlopeStage) (ha : a ∈ ss) := prob a (List.mem_cons_of_mem _ ha)
    have first := ih (i+1) (enterSlope s.gate s.slopes.first i x) tail
      (fun y hy => bound y (.first hy))
    have second := ih (i+1) (enterSlope s.gate s.slopes.second i x) tail
      (fun y hy => bound y (.second hy))
    simp only [meanSlope, enterSlope_mean, meanSlope_blend, blend]
    by_cases zero : s.slopes.probability = 0
    · simpa [zero] using second
    · have pos := lt_of_le_of_ne p.1 (Ne.symm zero)
      linarith only [mul_lt_mul_of_pos_left first pos,
        mul_le_mul_of_nonneg_left second.le (sub_nonneg.mpr p.2)]

end TFNP.QuadraticKKT.Backpropagation
