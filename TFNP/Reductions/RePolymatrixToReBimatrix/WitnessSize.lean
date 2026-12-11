import TFNP.Reductions.RePolymatrixToReBimatrix.RecoveredProfile
import TFNP.Problems.SparseWinLoseBimatrixWSNE

/-!
# Encoded size of recovered polymatrix profiles

The target game has two square matrices with constant-size entries.
Its encoding length is quadratic in the number of source players.
Conditioning on a primary pair multiplies two pairs of rational fields
and adds the products, so the recovered coordinates grow only linearly
in the bit length of the target witness.
-/

namespace TFNP.RePolymatrixToReBimatrix

open PTime.Encoding Polymatrix
open RestrictedPolymatrixWSNE (GameData)

private theorem bitCount_le_iff (n k : Nat) : Rational.bitCount n ≤ k ↔ n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
    rw [Rational.bitCount, pow_zero]
    split <;> omega
  | succ k ih =>
    rw [Rational.bitCount, pow_succ]
    split
    · have pos := Nat.two_pow_pos k
      omega
    · rw [Nat.add_le_add_iff_right, ih]
      omega

private theorem zero_length : Rational.zero.encodedLength = 6 := by
  norm_num [Rational.zero, Rational.encodedLength, Rational.bitCount]

private theorem natAbs_lt_pow_of_length (r : Rational) (B : Nat) (length : r.encodedLength ≤ B) :
    r.numerator.natAbs < 2 ^ B := by
  have h : Rational.bitCount r.numerator.natAbs ≤ B := by unfold Rational.encodedLength at length; omega
  exact (bitCount_le_iff _ _).mp h

private theorem denominator_lt_pow_of_length (r : Rational) (B : Nat) (length : r.encodedLength ≤ B) :
    r.denominator < 2 ^ B := by
  have h : Rational.bitCount r.denominator ≤ B := by unfold Rational.encodedLength at length; omega
  exact (bitCount_le_iff _ _).mp h

private theorem normalize_size_le (r : Rational) (k : Nat)
    (numerator : r.numerator.natAbs < 2 ^ k) (denominator : r.denominator < 2 ^ k) :
    r.normalize.encodedLength ≤ 6 + 4 * k := by
  unfold Rational.normalize
  split
  · rw [zero_length]
    omega
  ·
    let d := Rational.gcd r.numerator.natAbs r.denominator
    have exactDivision : d ∣ r.numerator.natAbs := by
      unfold d
      rw [Rational.gcd_eq]
      exact Nat.gcd_dvd_left _ _
    have numeratorDiv : (r.numerator / Int.ofNat d).natAbs = r.numerator.natAbs / d := by
      exact Int.natAbs_ediv_of_dvd (Int.natCast_dvd.mpr exactDivision)
    have hnum := (bitCount_le_iff _ k).mpr ((Nat.div_le_self r.numerator.natAbs d).trans_lt numerator)
    have hden := (bitCount_le_iff _ k).mpr ((Nat.div_le_self r.denominator d).trans_lt denominator)
    change 4 + 2 * Rational.bitCount (r.numerator / Int.ofNat d).natAbs +
      2 * Rational.bitCount (r.denominator / d) ≤ _
    rw [numeratorDiv]
    omega

theorem conditionalOne_size_le (zero one : Rational) (B : Nat)
    (hzero : zero.encodedLength ≤ B) (hone : one.encodedLength ≤ B) :
    (conditionalOne zero one).encodedLength ≤ 10 + 8 * B := by
  let left := zero.numerator * Int.ofNat one.denominator
  let right := one.numerator * Int.ofNat zero.denominator
  have leftSmall : left.natAbs < 2 ^ (B + B) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (natAbs_lt_pow_of_length _ _ hzero)
      (denominator_lt_pow_of_length _ _ hone)
  have rightSmall : right.natAbs < 2 ^ (B + B) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (natAbs_lt_pow_of_length _ _ hone)
      (denominator_lt_pow_of_length _ _ hzero)
  have sumSmall : (left + right).natAbs < 2 ^ (B + B + 1) := by
    have triangle := Int.natAbs_add_le left right
    rw [pow_succ]
    omega
  have rightSmall' : right.natAbs < 2 ^ (B + B + 1) := by
    rw [pow_succ]
    omega
  change (Rational.normalize ⟨right, (left + right).natAbs⟩).encodedLength ≤ _
  have h := normalize_size_le ⟨right, (left + right).natAbs⟩ (B + B + 1) rightSmall' sumSmall
  omega

private theorem payoff_size (x : RePolymatrix.Instance) (n offset : Nat) (player : Bool) (a b : Move) :
    (payoff n offset (side x.val player) (side x.val (!player)) x.val.game.edges a b).encodedLength ≤ 14 := by
  cases a <;> cases b
  · rename_i i s j t
    rcases primary_small x (side x.val player)[i]? (side x.val (!player))[j]? s t with h | h | h
    all_goals rw [payoff, h]; norm_num [Rational.zero, Rational.one, Rational.encodedLength, Rational.bitCount]
  all_goals
    simp only [payoff, secondaryPayoff]
    split <;> norm_num [ReBimatrix.eight, Rational.zero, Rational.one, Rational.encodedLength, Rational.bitCount]

private theorem payoffMatrix_size (x : RePolymatrix.Instance) (n offset : Nat) (player : Bool) :
    probabilityProfileSize (payoffMatrix n offset (side x.val player) (side x.val (!player)) x.val.game.edges) ≤
      1 + moveCount n * (4 + 17 * moveCount n) := by
  unfold probabilityProfileSize
  have bound (a : Move) : probabilityRowSize ((moves n).map
      (payoff n offset (side x.val player) (side x.val (!player)) x.val.game.edges a)) ≤ 1 + 17 * moveCount n := by
    unfold probabilityRowSize
    have h := listSize_le Rational.encodedLength ((moves n).map
      (payoff n offset (side x.val player) (side x.val (!player)) x.val.game.edges a)) 14 (by
        intro r hr
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hr
        exact payoff_size x n offset player a b)
    rw [List.length_map, moves_length] at h
    simpa only [Nat.mul_comm 17] using h
  have h := listSize_le probabilityRowSize
    (payoffMatrix n offset (side x.val player) (side x.val (!player)) x.val.game.edges)
    (1 + 17 * moveCount n) (by
    intro row hrow
    unfold payoffMatrix at hrow
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hrow
    exact bound a)
  simpa only [payoffMatrix, List.length_map, moves_length, ← Nat.add_assoc, Nat.reduceAdd] using h

private theorem bimatrix_encodedSize (m : Nat) (left right : PayoffMatrix) :
    (⟨[List.replicate m (), List.replicate m ()], [⟨0, 1, left, right⟩]⟩ : Game).encodedSize =
      19 + 8 * m + probabilityProfileSize left + probabilityProfileSize right := by
  rw [Game.encodedSize_eq]
  change (constructor 0
      (constructor 1
        (unitPortsEncoding.encode (List.replicate m ()) ++
          (constructor 1 (unitPortsEncoding.encode (List.replicate m ()) ++ (constructor 0 [] ++ [])) ++ [])) ++
        (constructor 1
          (constructor 0 (encodeNat 0 ++ (encodeNat 1 ++
            (probabilityProfileEncoding.encode left ++ (probabilityProfileEncoding.encode right ++ [])))) ++
            (constructor 0 [] ++ [])) ++ []))).length = _
  have units : (unitPortsEncoding.encode (List.replicate m ())).length = 4 * m + 1 := by
    rw [BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length, List.length_replicate]
  simp only [constructor, encodeNat_zero, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
    units, ← probabilityProfileSize_eq]
  omega

/-- A uniform bound for the encoded matrix game, including all headers. -/
theorem buildGame_encodedSize_succ_le (x : RePolymatrix.Instance) :
    (buildGame x.val).encodedSize + 1 ≤ 512 * (x.val.game.players.length + 1)^2 := by
  let n := sideSize x.val
  let m := moveCount n
  have size : n ≤ x.val.game.players.length := by
    exact max_le (List.length_filter_le .. |>.trans_eq List.length_range)
      (List.length_filter_le .. |>.trans_eq List.length_range)
  have mBound : m ≤ 3 * (x.val.game.players.length + 1) := by unfold m moveCount; omega
  have h := bimatrix_encodedSize m
    (payoffMatrix n (n + 1) (side x.val false) (side x.val true) x.val.game.edges)
    (payoffMatrix n n (side x.val true) (side x.val false) x.val.game.edges)
  change (buildGame x.val).encodedSize = _ at h
  rw [h]
  have left := payoffMatrix_size x n (n + 1) false
  have right := payoffMatrix_size x n n true
  simp only [Bool.not_false] at left
  simp only [Bool.not_true] at right
  change probabilityProfileSize _ ≤ 1 + m * (4 + 17 * m) at left right
  have square : m * m ≤ (3 * (x.val.game.players.length + 1)) * (3 * (x.val.game.players.length + 1)) :=
    Nat.mul_le_mul mBound mBound
  have pos : 1 ≤ (x.val.game.players.length + 1)^2 := Nat.one_le_pow _ _ (by omega)
  nlinarith only [left, right, mBound, square, pos, Nat.zero_le x.val.game.players.length]

private theorem listSize_field_le (size : α → Nat) (xs : List α) {a : α} (member : a ∈ xs) :
    size a ≤ listSize size xs := by
  induction xs with
  | nil => simp at member
  | cons b bs ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · simp only [listSize]
      omega
    · have bound := ih rest
      simp only [listSize]
      omega

private theorem profile_coordinate_size (p : Profile) (i a : Nat) :
    (p.prob i a).encodedLength ≤ probabilityProfileSize p + 6 := by
  unfold Profile.prob Profile.row probabilityAt
  cases row : p[i]? with
  | none => simp [zero_length]
  | some xs =>
    simp only [Option.getD_some]
    cases entry : xs[a]? with
    | none => simp [zero_length]
    | some r =>
      simp only [Option.getD_some]
      have inside := listSize_field_le Rational.encodedLength xs (List.mem_of_getElem? entry)
      have total := listSize_field_le probabilityRowSize p (List.mem_of_getElem? row)
      change r.encodedLength ≤ probabilityProfileSize p + 6
      exact (inside.trans total).trans (Nat.le_add_right _ _)

private theorem targetWitnessLimit_le (x : RePolymatrix.Instance) :
    SparseWinLoseBimatrixWSNE.witnessLimit (buildGame x.val) ≤
      ((16 + 8 * profileCutoffCoefficient) * 512^45) * (x.val.game.players.length + 1)^90 := by
  let n := x.val.game.players.length + 1
  let c := 16 + 8 * profileCutoffCoefficient
  calc
    _ ≤ c * ((buildGame x.val).encodedSize + 1)^45 := SparseWinLoseBimatrixWSNE.witnessLimit_le _
    _ ≤ c * (512 * n^2)^45 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (buildGame_encodedSize_succ_le x) 45)
    _ = _ := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]

/-- Every profile admitted by the target budget fits the source budget
after exact recovery, including probabilities at the target cutoff. -/
theorem recoverProfile_checkBudget (x : RePolymatrix.Instance) (p : Profile)
    (bounded : probabilityProfileSize p ≤ SparseWinLoseBimatrixWSNE.witnessLimit (buildGame x.val)) :
    RePolymatrix.checkBudget x.val (recoverProfile (x.val, p)) = true := by
  unfold RePolymatrix.checkBudget
  simp only [List.all_eq_true, decide_eq_true_eq]
  intro r member
  unfold recoverProfile at member
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  let player := if colorAt x.val.colors i then 1 else 0
  let pair := if colorAt x.val.colors i then (side x.val true).idxOf i else (side x.val false).idxOf i
  let limit := SparseWinLoseBimatrixWSNE.witnessLimit (buildGame x.val)
  have a (index : Nat) : (p.prob player index).encodedLength ≤ limit + 6 :=
    (profile_coordinate_size p player index).trans (Nat.add_le_add_right bounded 6)
  have size := conditionalOne_size_le _ _ (limit + 6) (a (2 * pair)) (a (2 * pair + 1))
  change (conditionalOne (p.prob player (2 * pair)) (p.prob player (2 * pair + 1))).encodedLength ≤ _
  rw [RePolymatrix.coordinateBound_eq]
  let n := x.val.game.players.length + 1
  let c := (16 + 8 * profileCutoffCoefficient) * 512^45
  have one : 1 ≤ n^90 := Nat.one_le_pow _ _ (by omega)
  have limitLe : limit ≤ c * n^90 := targetWitnessLimit_le x
  have multiplier : 58 + 8 * c ≤ RePolymatrix.coordinateBoundCoefficient := by decide
  calc
    _ ≤ 10 + 8 * (limit + 6) := size
    _ ≤ 58 + (8 * c) * n^90 := by linarith only [Nat.mul_le_mul_left 8 limitLe]
    _ ≤ (58 + 8 * c) * n^90 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add_right (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 58 one) _
    _ ≤ _ := Nat.mul_le_mul_right _ multiplier

end TFNP.RePolymatrixToReBimatrix
