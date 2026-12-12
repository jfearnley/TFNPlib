import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram
import Mathlib.Tactic

/-!
# Store a Boolean computation in one arithmetic register

Use base four and digits zero and one. The gap between the two first-digit
intervals makes extraction exact using bounded subtraction and scaling.
Two scratch registers suffice for lookup. A third can retain the first
operand while looking up the second.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits

open RegisterProgram

def bitValue (b : Bool) : Rat := if b then 1 else 0

def packed : List Bool → Rat
  | [] => 0
  | b :: rest => (bitValue b + packed rest) / 4

theorem packed_bounds (bits : List Bool) : 0 ≤ packed bits ∧ packed bits ≤ 1 / 3 := by
  induction bits with
  | nil => norm_num [packed]
  | cons b rest ih =>
    obtain ⟨low, high⟩ := ih
    cases b <;> simp only [packed, bitValue, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

def leading (word : Rat) : Rat := clip (8 * clip (word - 1 / 8))

theorem leading_packed (b : Bool) (bits : List Bool) : leading (packed (b :: bits)) = bitValue b := by
  obtain ⟨lo, hi⟩ := packed_bounds bits
  cases b with
  | false =>
    change clip (8 * clip ((0 + packed bits) / 4 - 1 / 8)) = 0
    have below : (0 + packed bits) / 4 - 1 / 8 ≤ 0 := by linarith
    have clipped : clip ((0 + packed bits) / 4 - 1 / 8) = 0 := by
      unfold clip
      rw [max_eq_right below, min_eq_left (by decide)]
    rw [clipped]
    norm_num [clip]
  | true =>
    change clip (8 * clip ((1 + packed bits) / 4 - 1 / 8)) = 1
    have lower : 0 ≤ (1 + packed bits) / 4 - 1 / 8 := by linarith
    have upper : (1 + packed bits) / 4 - 1 / 8 ≤ 1 := by linarith
    rw [clip_eq_of_inUnit lower upper, clip]
    have ge : 1 ≤ 8 * ((1 + packed bits) / 4 - 1 / 8) := by linarith
    exact min_eq_right (ge.trans (le_max_left ..))

def dropLeading (word : Rat) : Rat := clip (4 * clip (word - clip (leading word / 4)))

theorem dropLeading_packed (b : Bool) (bits : List Bool) :
    dropLeading (packed (b :: bits)) = packed bits := by
  have ⟨lo, hi⟩ := packed_bounds bits
  have scaled : clip (bitValue b / 4) = bitValue b / 4 := by
    apply clip_eq_of_inUnit <;> cases b <;> norm_num [bitValue]
  have subtract : packed (b :: bits) - bitValue b / 4 = packed bits / 4 := by
    simp only [packed]
    ring
  have unclip : clip (packed bits / 4) = packed bits / 4 :=
    clip_eq_of_inUnit (by linarith) (by linarith)
  rw [dropLeading, leading_packed, scaled, subtract, unclip]
  have four : 4 * (packed bits / 4) = packed bits := by ring
  rw [four, clip_eq_of_inUnit lo (show packed bits ≤ 1 by linarith)]

theorem packed_snoc (bits : List Bool) (b : Bool) :
    packed (bits ++ [b]) = packed bits + bitValue b / 4^(bits.length+1) := by
  induction bits with
  | nil => simp [packed]
  | cons a bits ih =>
    simp only [List.cons_append, List.length_cons, packed, ih, pow_succ]
    ring

inductive Scratch where
  | first
  | second

def Scratch.index : Scratch → Nat
  | .first => 6
  | .second => 7

/-- Read the leading digit of register 5 into one scratch register. -/
def readLeading (d : Scratch) : Program :=
  let t := d.index
  [⟨t, .constant ⟨1, 8⟩⟩, ⟨t, .sub 5 t⟩, ⟨t, .scale ⟨8, 1⟩ t⟩]

/-- Remove the leading digit from register 5. The scratch value is used
only until the next read. -/
def shift (d : Scratch) : Program :=
  let t := d.index
  readLeading d ++ [⟨t, .scale ⟨1, 4⟩ t⟩, ⟨5, .sub 5 t⟩, ⟨5, .scale ⟨4, 1⟩ 5⟩]

def fetch (d : Scratch) (ticks : List Unit) : Program :=
  [⟨5, .copy 4⟩] ++ (List.range ticks.length).flatMap (fun _ => shift d) ++ readLeading d

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits
