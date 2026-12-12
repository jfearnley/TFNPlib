import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.PlayerRecovery
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneConstruction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.StageOneInputs

/-!
# Composed recovery through the level-eight passes

Recover first from the column simulation and then from the row
simulation. With target tolerance proportional to the inverse fifth
power of the final action count, the two quadratic losses still leave
half the restricted bimatrix tolerance at coefficient one quarter.
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation

open Polymatrix

def stageOneTolerance (actions : Nat) : Rational :=
  ⟨1, 192 * 17088^2 * actions^5⟩

def stageOneAccuracy (actions : Nat) : Rat := (stageOneTolerance actions).toRat

def intermediateTolerance (ε : Rational) (intermediateActions : Nat) : Rational :=
  ε.mulRaw ⟨Int.ofNat (17088 * intermediateActions^2), 1⟩

def recoverStageOne (ε : Rational) (g : Game) (p : Profile) : Profile :=
  let middle := simulatePlayer .eight false g
  let η := intermediateTolerance ε (middle.actionCount 0)
  recoverPlayer .eight η false g (recoverPlayer .eight ε true middle p)

theorem stageOneTolerance_valid {k : Nat} (positive : 0 < k) :
    (stageOneTolerance k).valid = true := by
  apply (Rational.valid_iff _).mpr
  refine ⟨?_, ?_⟩
  · change 0 < 192 * 17088^2 * k^5
    positivity
  · change (1 : Nat).gcd (192 * 17088^2 * k^5) = 1
    exact Nat.gcd_one_left _

theorem stageOneTolerance_value (k : Nat) :
    (stageOneTolerance k).toRat = 1 / (192 * 17088^2 * (k : Rat)^5) := by
  rw [Rational.toRat_eq_div]
  change (1 : Rat) / ((192 * 17088^2 * k^5 : Nat) : Rat) = _
  push_cast
  norm_num

theorem intermediateTolerance_value (ε : Rational) (m : Nat) :
    (intermediateTolerance ε m).toRat = 17088 * (m : Rat)^2 * ε.toRat := by
  rw [intermediateTolerance, Rational.mulRaw_toRat, Rational.toRat_eq_div
    (⟨Int.ofNat (17088 * m^2), 1⟩ : Rational)]
  change ε.toRat * ((((17088 * m^2 : Nat) : Int) : Rat) / (1 : Rat)) = _
  push_cast
  ring

private theorem tolerance_bounds {n m k : Nat} (positive : 0 < n) (nm : n ≤ m) (mk : m ≤ k) :
    let ε := stageOneTolerance k
    let η := intermediateTolerance ε m
    0 ≤ ε.toRat ∧ 0 ≤ η.toRat ∧ ε.toRat ≤ 1 / (528 * (m : Rat)^2) ∧
      η.toRat ≤ 1 / (528 * (n : Rat)^2) ∧ 17088 * (n : Rat)^2 * η.toRat ≤ 1 / (192 * (n : Rat)) := by
  dsimp only
  rw [intermediateTolerance_value]
  let ε := (stageOneTolerance k).toRat
  let η := 17088 * (m : Rat)^2 * ε
  have nOne : (1 : Rat) ≤ n := by exact_mod_cast positive
  have nmRat : (n : Rat) ≤ m := by exact_mod_cast nm
  have mkRat : (m : Rat) ≤ k := by exact_mod_cast mk
  have nPos : (0 : Rat) < n := by positivity
  have mPos : (0 : Rat) < m := nPos.trans_le nmRat
  have kPos : (0 : Rat) < k := mPos.trans_le mkRat
  have εNonnegative : 0 ≤ ε := by
    dsimp only [ε]
    rw [stageOneTolerance_value]
    exact div_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg kPos.le _))
  have ηNonnegative : 0 ≤ η := by dsimp only [η]; positivity
  have power : (n : Rat)^2 * (m : Rat)^2 * (n : Rat) ≤ (k : Rat)^5 := by
    calc
      _ ≤ (k : Rat)^2 * (k : Rat)^2 * (k : Rat) := by
        have nk := nmRat.trans mkRat
        gcongr
      _ = _ := by ring
  have final : 17088 * (n : Rat)^2 * η ≤ 1 / (192 * (n : Rat)) := by
    dsimp only [η, ε]
    rw [stageOneTolerance_value]
    have form : 17088 * (n : Rat)^2 * (17088 * (m : Rat)^2 *
        (1 / (192 * 17088^2 * (k : Rat)^5))) =
        (17088^2 * (n : Rat)^2 * (m : Rat)^2) / (192 * 17088^2 * (k : Rat)^5) := by ring
    rw [form]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have scaled := mul_le_mul_of_nonneg_left power (by norm_num : (0 : Rat) ≤ 192 * 17088^2)
    linarith only [scaled]
  have final_le_one : 1 / (192 * (n : Rat)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have middleSmall : η ≤ 1 / (528 * (n : Rat)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 528 * (n : Rat)^2 * η := by ring
      _ ≤ 17088 * (n : Rat)^2 * η := by gcongr; norm_num
      _ ≤ 1 := final.trans final_le_one
  have middle_le_one : η ≤ 1 := middleSmall.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith)
  have εSmall : ε ≤ 1 / (528 * (m : Rat)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = 528 * (m : Rat)^2 * ε := by ring
      _ ≤ η := by dsimp only [η]; gcongr; norm_num
      _ ≤ 1 := middle_le_one
  exact ⟨εNonnegative, ηNonnegative, εSmall, middleSmall, final⟩

set_option maxHeartbeats 2000000 in
/-- An accepted target equilibrium recovers through both passes. The
size-indexed tolerance is small enough that the recovered profile
satisfies half the source tolerance for the fixed one-quarter coefficient. -/
theorem recoverStageOne_checked {rows columns : List Unit} {a b : PayoffMatrix}
    (size : rows.length = columns.length) (positive : 0 < columns.length)
    (validA : a.valid rows.length columns.length = true)
    (validB : b.valid columns.length rows.length = true)
    (shapeA : ReBimatrix.MatrixShape columns.length a) (shapeB : ReBimatrix.MatrixShape columns.length b)
    (δ : Rational) (δDen : 0 < δ.denominator) (δLower : 1 / (192 * (columns.length : Rat)) ≤ δ.toRat)
    (p : Profile)
    (accepted : let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
      let target := stageOneGame g
      checkSupportedProfile (stageOneTolerance (target.actionCount 0)) target p = true) :
    let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
    let ε := stageOneTolerance ((stageOneGame g).actionCount 0)
    checkSupportedProfile δ g (recoverStageOne ε g p) = true := by
  let g : Game := ⟨[rows, columns], [⟨0, 1, a, b⟩]⟩
  let parts := (List.range columns.length).partition (selectedColumn .eight a)
  let rs := rowActions parts.1 rows
  let cs := columnActions parts.1 parts.2
  let rows₁ := rs.map (fun _ => ())
  let cols₁ := cs.map (fun _ => ())
  let a₁ : PayoffMatrix := rs.map fun i => cs.map (leftPayoff .eight a i)
  let b₁ : PayoffMatrix := cs.map fun j => rs.map (rightPayoff b j)
  let middle : Game := ⟨[rows₁, cols₁], [⟨0, 1, a₁, b₁⟩]⟩
  let n := columns.length
  let m := rows₁.length
  let k := (stageOneGame g).actionCount 0
  let ε := stageOneTolerance k
  let η := intermediateTolerance ε m
  have sizes := simulate_actionCount .eight rows columns a b
  have square : rows₁.length = cols₁.length := by
    change (simulate .eight rows columns a b).actionCount 0 =
      (simulate .eight rows columns a b).actionCount 1
    rw [sizes.1, sizes.2, size]
  have grow₁ : n ≤ m := by
    change columns.length ≤ (simulate .eight rows columns a b).actionCount 0
    rw [sizes.1, size]
    omega
  have grow₂ : m ≤ k := by
    change rows₁.length ≤ (simulate .eight cols₁ rows₁ b₁ a₁).actionCount 1
    rw [(simulate_actionCount .eight cols₁ rows₁ b₁ a₁).2]
    omega
  have positive₁ : 0 < cols₁.length := square ▸ (positive.trans_le grow₁)
  have εDen := ((Rational.valid_iff _).mp (stageOneTolerance_valid (positive.trans_le (grow₁.trans grow₂)))).1
  have ηDen : 0 < η.denominator := Rational.mulRaw_pos εDen (show (0 : Nat) < 1 by decide)
  obtain ⟨εNonnegative, ηNonnegative, εSmall, ηSmall, error⟩ := tolerance_bounds positive grow₁ grow₂
  have validA₁ : a₁.valid rows₁.length cols₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid rs cs _ (leftPayoff_valid .eight a _ _ validA)
  have validB₁ : b₁.valid cols₁.length rows₁.length = true := by
    simpa only [rows₁, cols₁, List.length_map] using
      table_valid cs rs _ (rightPayoff_valid b _ _ validB)
  have shapeA₁ : BimatrixStageOne.CoveredMatrix rows₁.length a₁ := by
    simpa only [rows₁, List.length_map] using active_stageOne rows columns a size validA shapeA
  have shapeB₁ : ReBimatrix.MatrixShape rows₁.length b₁ := by
    rw [square]
    simpa only [cols₁, List.length_map] using passive_reBimatrix .eight rows columns a b size validB shapeB
  have condition₁ := SourcePayoffs.ofReBimatrix (size ▸ validA) shapeA shapeB
  have condition₂ := SourcePayoffs.ofReAndStageOne (square.symm ▸ validB₁) shapeB₁ shapeA₁
  have back₂ : checkSupportedProfile η middle (recoverPlayer .eight ε true middle p) = true := by
    apply recoverPlayer_checked true condition₂ square positive₁ validA₁ validB₁ ε η εDen ηDen εNonnegative
    · exact square ▸ εSmall
    · have value : η.toRat = 17088 * (m : Rat)^2 * ε.toRat := intermediateTolerance_value ε m
      rw [value, ← square]
    · exact accepted
  exact recoverPlayer_checked false condition₁ size positive validA validB η δ ηDen δDen ηNonnegative
    ηSmall (error.trans δLower) _ back₂

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation
