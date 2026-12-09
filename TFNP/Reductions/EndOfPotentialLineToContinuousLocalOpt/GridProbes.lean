module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.SoftAddress

/-!
# Five shifted address probes for Cartesian grid interpolation

Each probe shifts both coordinates by a separate fixed amount. A coordinate
lies in the ramp of at most one probe, so at least three of the five probes
read both addresses exactly. A successful shift can cross just one grid line.
-/

namespace TFNP.MeteredSubdivision

@[expose] public section

def probeMargin : ℚ := 1/32

def probeOffset (i : Fin 5) : ℚ := (i.val : ℚ)/16

def probeCarry (fraction : ℚ) (i : Fin 5) : Nat := if fraction+probeOffset i < 1 then 0 else 1

def probeFraction (fraction : ℚ) (i : Fin 5) : ℚ := fraction+probeOffset i-probeCarry fraction i

def probeSafe (fraction : ℚ) (i : Fin 5) : Prop := probeFraction fraction i+probeMargin ≤ 1

theorem probeOffset_range (i : Fin 5) : 0 ≤ probeOffset i ∧ probeOffset i ≤ 1/4 := by
  have bound : i.val ≤ 4 := Nat.le_of_lt_succ i.isLt
  have small : (i.val : ℚ) ≤ 4 := by exact_mod_cast bound
  have nonneg : 0 ≤ (i.val : ℚ) := by positivity
  unfold probeOffset
  constructor <;> linarith

theorem probeFraction_nonneg (fraction : ℚ) (i : Fin 5) (nonneg : 0 ≤ fraction) : 0 ≤ probeFraction fraction i := by
  have shift := (probeOffset_range i).1
  unfold probeFraction probeCarry
  split <;> push_cast <;> linarith

private theorem probeUnsafe_band (fraction : ℚ) (upper : fraction < 1) (i : Fin 5)
    (missed : ¬probeSafe fraction i) : 31/32 < fraction+probeOffset i ∧ fraction+probeOffset i < 1 := by
  have shift := (probeOffset_range i).2
  unfold probeSafe probeFraction probeCarry probeMargin at missed
  by_cases carry : fraction+probeOffset i < 1
  · rw [ite_eq_left carry,Nat.cast_zero,sub_zero] at missed
    exact ⟨by linarith,carry⟩
  · rw [ite_eq_right carry,Nat.cast_one] at missed
    linarith

private theorem orderedProbes_separated (i j : Fin 5) (h : i.val < j.val) :
    probeOffset i + 1/16 ≤ probeOffset j := by
  have shift : (i.val : ℚ)+1 ≤ j.val := by exact_mod_cast h
  unfold probeOffset
  linarith

theorem unsafeProbe_unique (fraction : ℚ) (upper : fraction < 1) (i j : Fin 5)
    (first : ¬probeSafe fraction i) (second : ¬probeSafe fraction j) : i = j := by
  obtain ⟨lowerI,upperI⟩ := probeUnsafe_band fraction upper i first
  obtain ⟨lowerJ,upperJ⟩ := probeUnsafe_band fraction upper j second
  rcases lt_trichotomy i.val j.val with before | equal | after
  · linarith [orderedProbes_separated i j before]
  · exact Fin.ext equal
  · linarith [orderedProbes_separated j i after]

theorem probeAddress_exact (width index : Nat) (fraction : ℚ) (i : Fin 5)
    (nonneg : 0 ≤ fraction) (fits : index+1 < 2^width) (safe : probeSafe fraction i) :
    softAddress probeMargin width ((index : ℚ)+fraction+probeOffset i) =
      (gridAddress width (index+probeCarry fraction i)).map (fun bit => if bit then (1 : ℚ) else 0) := by
  have carry : probeCarry fraction i ≤ 1 := by unfold probeCarry; split <;> omega
  have room : index+probeCarry fraction i < 2^width := by omega
  have input : (index : ℚ)+fraction+probeOffset i =
      ((index+probeCarry fraction i : Nat) : ℚ)+probeFraction fraction i := by
    simp only [Nat.cast_add,probeFraction]
    ring
  rw [input]
  exact softAddress_exact width _ probeMargin _ room (by norm_num [probeMargin])
    (probeFraction_nonneg fraction i nonneg) safe

end

end TFNP.MeteredSubdivision
