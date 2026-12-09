import TFNP.Reductions.EndOfLineToStrongSperner.SnakeEmbedding
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-! # Fold a binary-width axis down to constant width -/

namespace TFNP.PlanarPath

open PTime.Encoding LinearSystem

structure FoldStep where
  originalLast : Nat
  chunk : Nat
  deriving DecidableEq, Repr, BinaryEncoding

def foldedLast (n : Nat) : Nat :=
  if n ≤ 7 then n else (n+2)/3+2

private theorem foldedLast_le (n : Nat) : foldedLast n ≤ n := by
  unfold foldedLast
  split <;> omega

private theorem large_shrinks (n : Nat) (large : 7 < n) :
    3*foldedLast n ≤ 2*n := by
  rw [foldedLast,ite_eq_right (by omega)]
  omega

theorem double_fold_bound (n : Nat) : foldedLast (foldedLast n) ≤ max 7 (n/2) := by
  by_cases small : foldedLast (foldedLast n) ≤ 7
  · exact small.trans (le_max_left ..)
  · have firstLarge := (Nat.lt_of_not_ge small).trans_le (foldedLast_le (foldedLast n))
    have nLarge := firstLarge.trans_le (foldedLast_le n)
    have first := large_shrinks n nLarge
    have second := large_shrinks (foldedLast n) firstLarge
    have half : foldedLast (foldedLast n) ≤ n/2 := by omega
    exact half.trans (le_max_right ..)

def foldTick (acc : Nat × List FoldStep) : Nat × List FoldStep :=
  let (n,steps) := acc
  if n ≤ 7 then acc
  else
    let s := (n+2)/3
    (s+2,⟨n,s⟩::steps)

def axisFoldSchedule (n : Nat) : Nat × List FoldStep :=
  let fuel := magnitudeWidth n
  (fuel ++ fuel).foldl (fun acc _ => foldTick acc) (n,[])

theorem foldTick_width (acc : Nat × List FoldStep) : (foldTick acc).1 = foldedLast acc.1 := by
  rcases acc with ⟨n,steps⟩
  by_cases small : n ≤ 7 <;> simp [foldTick,foldedLast,small]

theorem foldTick_bounds (n : Nat) (large : 7 < n) :
    let s := (n+2)/3
    3 ≤ s ∧ n ≤ 3*s ∧ s+2 ≤ n := by
  omega


private theorem below_power_of_width (n : Nat) : n < 2^(magnitudeWidth n).length := by
  rw [magnitudeWidth]
  split
  · rename_i zero
    simp [zero]
  · rw [List.length_cons,pow_succ]
    have previous := below_power_of_width (n/2)
    omega
termination_by n

private theorem pairedFolds_small (d n : Nat) (small : n < 2^d) :
    ((foldedLast^[d+d]) n) ≤ 7 := by
  induction d generalizing n with
  | zero =>
    simp only [Nat.zero_add,Function.iterate_zero,id] at *
    omega
  | succ d ih =>
    rw [show d+1+(d+1) = (d+d)+2 by omega,Function.iterate_add_apply]
    let k := foldedLast (foldedLast n)
    have bound : k ≤ max 7 (n/2) := double_fold_bound n
    change ((foldedLast^[d+d]) k) ≤ 7
    by_cases low : k ≤ 7
    · have keeps (j : Nat) : ((foldedLast^[j]) k) ≤ 7 := by
        induction j with
        | zero => exact low
        | succ j rec => rw [Function.iterate_succ_apply']; exact (foldedLast_le _).trans rec
      exact keeps _
    · apply ih
      rw [Nat.pow_succ] at small
      omega

theorem axisFoldSchedule_small (n : Nat) : (axisFoldSchedule n).1 ≤ 7 := by
  have rounds (initial : Nat × List FoldStep) (fuel : List Unit) :
      (fuel.foldl (fun acc _ => foldTick acc) initial).1 =
        ((foldedLast^[fuel.length]) initial.1) := by
    induction fuel generalizing initial with
    | nil => rfl
    | cons _ tail ih =>
      rw [List.foldl_cons,ih,foldTick_width,List.length_cons,Function.iterate_succ_apply]
  unfold axisFoldSchedule
  rw [rounds,List.length_append]
  exact pairedFolds_small _ _ (below_power_of_width n)

ptime_compile axisFoldSchedule

end TFNP.PlanarPath
