import TFNP.Data.Finite
import TFNP.Data.RationalOrder

/-!
# Finite-grid witnesses for continuous local optimization

Minimize the potential over a finite grid. If the minimizing grid point
fails the local-optimum inequality, rounding its image back to the grid
produces a pair that violates the claimed Lipschitz bound on the potential.

## References

Daskalakis and Papadimitriou introduced the local-optimum and Lipschitz
violation alternatives in [Continuous Local Search](https://people.csail.mit.edu/costis/CLS.pdf).
Fearnley, Goldberg, Hollender and Savani use the three-dimensional cube in
Definition 4 of [The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929).
-/

namespace TFNP.ContinuousLocalOpt

abbrev Point := Fin 3 → Rat

def InCube (x : Point) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1

def squaredDistance (x y : Point) : Rat :=
  (x 0 - y 0)^2 + (x 1 - y 1)^2 + (x 2 - y 2)^2

def gridPoint (m : Nat) (k : Fin 3 → Fin (m + 1)) : Point :=
  fun i => (k i).val / (m : Rat)

theorem gridPoint_inCube {m : Nat} (positive : 0 < m) (k : Fin 3 → Fin (m + 1)) :
    InCube (gridPoint m k) := by
  intro i
  have h : (0 : Rat) < (m : Rat) := by exact_mod_cast positive
  have bound : ((k i).val : Rat) ≤ (m : Rat) := by
    exact_mod_cast (Nat.le_of_lt_succ (k i).isLt)
  exact ⟨div_nonneg (by positivity) h.le, (div_le_iff₀ h).2 (by simpa using bound)⟩

private theorem grid_coordinate {m : Nat} (positive : 0 < m) (t : Rat) (bounds : 0 ≤ t ∧ t ≤ 1) :
    ∃ k : Fin (m + 1), 0 ≤ t - (k.val : Rat) / m ∧ t - (k.val : Rat) / m ≤ 1 / m := by
  have hp : (0 : Rat) < (m : Rat) := by exact_mod_cast positive
  let scaled := t * (m : Rat)
  have scaledNonneg : 0 ≤ scaled := mul_nonneg bounds.1 hp.le
  have scaledUpper : scaled ≤ (m : Rat) := by
    have h := mul_le_mul_of_nonneg_right bounds.2 hp.le
    simpa only [one_mul] using h
  let lower := scaled.floor
  have floorLe : (lower : Rat) ≤ scaled := Rat.floor_le _
  have floorNext : scaled < (lower : Rat) + 1 := by
    simpa [lower] using Rat.lt_floor_add_one scaled
  have lowerNonneg : 0 ≤ lower := (Rat.le_floor_iff).2 (by simpa using scaledNonneg)
  let k := lower.toNat
  have back : (k : Int) = lower := Int.toNat_of_nonneg lowerNonneg
  have kRat : (k : Rat) = (lower : Rat) := by exact_mod_cast back
  have kBound : k ≤ m := by
    have h : (k : Rat) ≤ m := by rw [kRat]; exact floorLe.trans scaledUpper
    exact_mod_cast h
  refine ⟨⟨k, Nat.lt_succ_of_le kBound⟩, ?_, ?_⟩
  · change 0 ≤ t - (k : Rat) / m
    rw [sub_nonneg, div_le_iff₀ hp, kRat]
    exact floorLe
  · change t - (k : Rat) / m ≤ 1 / m
    calc
      t - (k : Rat) / m = (scaled - k) / m := by
        rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
      _ ≤ 1 / m := by
        apply div_le_div_of_nonneg_right _ hp.le
        rw [kRat]
        linarith

theorem exists_gridPoint_close {m : Nat} (positive : 0 < m) {t : Point} (bounds : InCube t) :
    ∃ k : Fin 3 → Fin (m + 1), squaredDistance t (gridPoint m k) ≤ 3 * (1 / (m : Rat))^2 := by
  classical
  choose k hk using fun i => grid_coordinate positive (t i) (bounds i)
  refine ⟨k, ?_⟩
  have oneCoordinate (i : Fin 3) : (t i - gridPoint m k i)^2 ≤ (1 / (m : Rat))^2 := by
    have h : 0 ≤ t i - gridPoint m k i ∧ t i - gridPoint m k i ≤ 1 / (m : Rat) := hk i
    exact pow_le_pow_left₀ h.1 h.2 2
  unfold squaredDistance
  linarith [oneCoordinate 0, oneCoordinate 1, oneCoordinate 2]

theorem grid_witness {m : Nat} (positive : 0 < m) (ε L : Rat) (εpos : 0 < ε) (Lnonneg : 0 ≤ L)
    (mesh : 2 * L / (m : Rat) ≤ ε) (potential : Point → Rat) (update : Point → Point)
    (inside : ∀ x, InCube x → InCube (update x)) :
    ∃ k : Fin 3 → Fin (m + 1),
      let x := gridPoint m k
      potential x - ε ≤ potential (update x) ∨
        ∃ j : Fin 3 → Fin (m + 1),
          let q := gridPoint m j
          L^2 * squaredDistance q (update x) < (potential q - potential (update x))^2 := by
  classical
  let cost := fun k : Fin 3 → Fin (m + 1) => potential (gridPoint m k)
  obtain ⟨k, minimum⟩ := Finite.exists_min cost
  refine ⟨k, ?_⟩
  let x := gridPoint m k
  by_cases optimum : potential x - ε ≤ potential (update x)
  · exact Or.inl optimum
  · right
    obtain ⟨j, hclose⟩ := exists_gridPoint_close positive (inside x (gridPoint_inCube positive k))
    refine ⟨j, ?_⟩
    let q := gridPoint m j
    change L^2 * squaredDistance q (update x) < (potential q - potential (update x))^2
    have sqSymm : squaredDistance q (update x) = squaredDistance (update x) q := by
      unfold squaredDistance
      ring
    rw [sqSymm]
    have minCost : potential x ≤ potential q := minimum j
    have gap : ε < potential q - potential (update x) := by linarith
    have gapSq := pow_lt_pow_left₀ (n := 2) gap εpos.le (by decide)
    have meshNonneg : 0 ≤ 2 * L / (m : Rat) :=
      div_nonneg (mul_nonneg (by decide) Lnonneg) (by exact_mod_cast Nat.zero_le m)
    have meshSq := pow_le_pow_left₀ meshNonneg mesh 2
    have sqBound := mul_le_mul_of_nonneg_left hclose (sq_nonneg L)
    have identity : (2 * L / (m : Rat))^2 = 4 * L^2 * (1 / (m : Rat))^2 := by ring
    rw [identity] at meshSq
    have productNonneg : 0 ≤ L^2 * (1 / (m : Rat))^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith

/-- This denominator uses one product of input integers even when the
tolerance is given in binary. -/
def meshDenominator (ε L : Rat) : Nat := 1 + 2 * L.num.natAbs * ε.den

theorem meshDenominator_pos (ε L : Rat) : 0 < meshDenominator ε L := by
  unfold meshDenominator
  omega

theorem meshDenominator_bound (ε L : Rat) (positive : 0 < ε) (nonneg : 0 ≤ L) :
    2 * L / (meshDenominator ε L : Rat) ≤ ε := by
  have denPos (r : Rat) : (0 : Rat) < (r.den : Rat) := by exact_mod_cast r.den_pos
  have Lnum : 0 ≤ L.num := Rat.num_nonneg.mpr nonneg
  have Lnat : (L.num.natAbs : Int) = L.num := Int.natAbs_of_nonneg Lnum
  have Lcast : (L.num.natAbs : Rat) = (L.num : Rat) := by
    simpa only [Int.cast_natCast] using congrArg (fun n : Int => (n : Rat)) Lnat
  have Lbound : L ≤ L.num.natAbs := by
    have denOne : (1 : Rat) ≤ (L.den : Rat) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr L.den_ne_zero)
    have nonnegative : (0 : Rat) ≤ (L.num : Rat) := by exact_mod_cast Lnum
    calc
      L = (L.num : Rat) / (L.den : Rat) := L.num_div_den.symm
      _ ≤ (L.num : Rat) := (div_le_iff₀ (denPos L)).2 (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left denOne nonnegative)
      _ = (L.num.natAbs : Rat) := Lcast.symm
  have εnum : 0 < ε.num := Rat.num_pos.mpr positive
  have εinteger : (1 : Rat) ≤ (ε.num : Rat) := by exact_mod_cast (show (1 : Int) ≤ ε.num by omega)
  have εmul : ε * ε.den = ε.num := by
    calc
      ε * ε.den = ((ε.num : Rat) / ε.den) * ε.den :=
        congrArg (fun t : Rat => t * ε.den) ε.num_div_den.symm
      _ = ε.num := div_mul_cancel₀ _ (denPos ε).ne'
  have εbound : (1 : Rat) ≤ ε * ε.den := εmul ▸ εinteger
  have meshPos : (0 : Rat) < (meshDenominator ε L : Rat) := by
    exact_mod_cast meshDenominator_pos ε L
  apply (div_le_iff₀ meshPos).2
  have prod := mul_le_mul_of_nonneg_left εbound (show (0 : Rat) ≤ 2 * (L.num.natAbs : Rat) by positivity)
  simp only [meshDenominator, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith

end TFNP.ContinuousLocalOpt
