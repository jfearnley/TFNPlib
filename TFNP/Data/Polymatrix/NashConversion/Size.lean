import TFNP.Data.Polymatrix.NashConversion.Executable
import TFNP.Data.Polymatrix.Size

/-!
# Encoded size of Nash-to-well-supported recovery

A changed probability has a denominator bounded by the product of the
discarded denominators and its own original denominator. The resulting
probability lies in the unit interval, so that same bound also controls
its numerator.
-/

namespace TFNP.Polymatrix.NashConversion

private theorem lt_pow_bitCount (n : Nat) : n < 2 ^ Rational.bitCount n := by
  rw [Rational.bitCount]
  split
  · omega
  · rw [pow_succ]
    have smaller := lt_pow_bitCount (n / 2)
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero (by assumption)) (by decide)

private theorem bitCount_le_of_lt_pow (n k : Nat) (h : n < 2 ^ k) : Rational.bitCount n ≤ k := by
  induction k generalizing n with
  | zero =>
    have eq : n = 0 := by simp only [pow_zero] at h; omega
    subst n
    rw [Rational.bitCount]
    decide
  | succ k ih =>
    rw [Rational.bitCount]
    split
    · exact Nat.zero_le _
    · apply Nat.succ_le_succ
      apply ih
      rw [pow_succ] at h
      omega

private theorem denominator_le_of_size (r : Rational) (bits : Nat) (h : r.encodedLength ≤ bits) :
    r.denominator ≤ 2 ^ bits := by
  exact (lt_pow_bitCount _).le.trans (Nat.pow_le_pow_right (by decide) (by
    unfold Rational.encodedLength at h
    omega))

private theorem size_le_of_probability (r : Rational) (bits : Nat) (prob : Rational.probability r = true)
    (den : r.denominator ≤ 2 ^ bits) : r.encodedLength ≤ 8 + 4 * bits := by
  simp only [Rational.probability, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at prob
  have abs : r.numerator.natAbs ≤ r.denominator := by
    exact_mod_cast (show (r.numerator.natAbs : Int) ≤ (r.denominator : Int) by
      rw [Int.natAbs_of_nonneg prob.1.2]
      exact prob.2)
  have smaller : 2 ^ bits < 2 ^ (bits + 1) := by
    rw [pow_succ]
    have pos : 0 < 2 ^ bits := Nat.two_pow_pos bits
    omega
  have numerator := bitCount_le_of_lt_pow _ _ ((abs.trans den).trans_lt smaller)
  have denominator := bitCount_le_of_lt_pow _ _ (den.trans_lt smaller)
  unfold Rational.encodedLength
  omega

private theorem sumRaw_denominator_le (qs : List Rational) (bits : Nat)
    (sizes : ∀ q ∈ qs, q.denominator ≤ 2 ^ bits) :
    (sumRaw qs).denominator ≤ 2 ^ (bits * qs.length) := by
  induction qs with
  | nil => change 1 ≤ 2 ^ (bits * 0); simp
  | cons q qs ih =>
    change max 1 q.denominator * (sumRaw qs).denominator ≤ 2 ^ (bits * (qs.length + 1))
    rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (bits * qs.length)) (2 ^ bits)]
    apply Nat.mul_le_mul
    · exact max_le (Nat.two_pow_pos bits) (sizes q (List.mem_cons_self ..))
    · exact ih (fun r hr => sizes r (List.mem_cons_of_mem q hr))

private theorem normalize_denominator_le (r : Rational) (upper : Nat) (positive : 1 ≤ upper)
    (bound : r.denominator ≤ upper) : r.normalize.denominator ≤ upper := by
  unfold Rational.normalize
  split
  · exact positive
  · exact (Nat.div_le_self _ _).trans bound

private theorem reallocateRow_denominator_le (ε : Rational) (scores probabilities : List Rational) (bits : Nat)
    (bound : ∀ a, (probabilityAt probabilities a).denominator ≤ 2 ^ bits) :
    ∀ q ∈ reallocateRow ε scores probabilities, q.denominator ≤ 2 ^ (bits * (scores.length + 1)) := by
  unfold reallocateRow
  dsimp only
  let best := bestAction scores
  let keep := fun a => ((probabilityAt scores best).subRaw (probabilityAt scores a)).le (ε.mulRaw ⟨1, 2⟩)
  let mass := sumRaw ((List.range scores.length).map
    fun a => if keep a then Rational.zero else probabilityAt probabilities a)
  let kept := fun a => if keep a then probabilityAt probabilities a else Rational.zero
  have keptBound (a : Nat) : (kept a).denominator ≤ 2 ^ bits := by
    unfold kept
    split
    · exact bound a
    · exact Nat.two_pow_pos _
  have massBound : mass.denominator ≤ 2 ^ (bits * scores.length) := by
    have h := sumRaw_denominator_le ((List.range scores.length).map
      fun a => if keep a then Rational.zero else probabilityAt probabilities a) bits (by
        intro q hq
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hq
        split
        · exact Nat.two_pow_pos _
        · exact bound a)
    simpa only [mass, List.length_map, List.length_range] using h
  intro q hq
  obtain ⟨a, _, eq⟩ := List.mem_map.mp hq
  rw [← eq]
  change (if a == best then ((kept a).addRaw mass).normalize else kept a).denominator ≤ _
  split
  · apply normalize_denominator_le _ _ (Nat.two_pow_pos _)
    change (kept a).denominator * mass.denominator ≤ _
    rw [Nat.mul_add, Nat.mul_one, pow_add, Nat.mul_comm (2 ^ (bits * scores.length)) (2 ^ bits)]
    exact Nat.mul_le_mul (keptBound a) massBound
  · exact (keptBound a).trans (Nat.pow_le_pow_right (by decide) (by
      rw [Nat.mul_comm bits (scores.length + 1)]
      exact Nat.le_mul_of_pos_left _ (by omega)))

private theorem field_le_listSize {α : Type} (size : α → Nat) (xs : List α)
    {q : α} (member : q ∈ xs) : size q ≤ listSize size xs := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp only [listSize]; omega
    · exact (ih tail).trans (Nat.le_add_left _ _)

private theorem probabilityAt_denominator_le (p : Profile) (bits : Nat)
    (bound : probabilityProfileSize p ≤ bits) (i a : Nat) :
    (p.prob i a).denominator ≤ 2 ^ bits := by
  cases row : p[i]? with
  | none =>
    simpa only [Profile.prob, Profile.row, row, Option.getD_none, probabilityAt, List.getElem?_nil] using
      (show Rational.zero.denominator ≤ 2 ^ bits from Nat.two_pow_pos bits)
  | some qs =>
    cases entry : qs[a]? with
    | none =>
      simpa only [Profile.prob, Profile.row, row, Option.getD_some, probabilityAt, entry, Option.getD_none] using
        (show Rational.zero.denominator ≤ 2 ^ bits from Nat.two_pow_pos bits)
    | some q =>
      have hq := field_le_listSize Rational.encodedLength qs (List.mem_of_getElem? entry)
      have hqs := field_le_listSize probabilityRowSize p (List.mem_of_getElem? row)
      have den := denominator_le_of_size q bits (hq.trans (hqs.trans bound))
      simpa only [Profile.prob, Profile.row, row, Option.getD_some, probabilityAt, entry] using den

/-- Bounds the recovery output by a polynomial in the old profile width
and the encoded game length. This applies whenever the recovered profile
passes the mixed-strategy check. -/
theorem convertProfile_size_le (ε : Rational) (g : Game) (p : Profile) (bits : Nat)
    (bound : probabilityProfileSize p ≤ bits) (mixed : checkMixedProfile g (convertProfile ε g p) = true) :
    probabilityProfileSize (convertProfile ε g p) ≤
      1 + (g.encodedSize + 1) * (4 + (g.encodedSize + 1) * (11 + 4 * (bits * (g.encodedSize + 1)))) := by
  let n := g.encodedSize + 1
  let out := convertProfile ε g p
  have rows : out.length ≤ n := by
    simp only [out, convertProfile, List.length_map, List.length_range]
    exact g.players_le_size.trans (Nat.le_succ _)
  have rowSize (row : List Rational) (member : row ∈ out) :
      probabilityRowSize row ≤ 1 + n * (11 + 4 * (bits * n)) := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    let scores := actionScores g p i
    have shorter : scores.length ≤ g.encodedSize := by
      rw [show scores.length = g.actionCount i from actionScores_length _ _ _]
      exact g.actionCount_le_size _
    have count : (reallocateRow ε scores (p.row i)).length ≤ n :=
      (reallocateRow_length _ _ _).trans_le (shorter.trans (Nat.le_succ _))
    have atRow : out.row i = reallocateRow ε scores (p.row i) := by
      simp only [out, convertProfile, Profile.row, List.getElem?_map, List.getElem?_range (List.mem_range.mp hi),
        Option.map_some, Option.getD_some, scores]
    have value (q : Rational) (member : q ∈ reallocateRow ε scores (p.row i)) :
        q.encodedLength ≤ 8 + 4 * (bits * n) := by
      have admissible := checkMixedProfile_probabilities g out mixed i q (atRow ▸ member)
      apply size_le_of_probability q _ admissible
      have den := reallocateRow_denominator_le ε scores (p.row i) bits
        (probabilityAt_denominator_le p bits bound i) q member
      exact den.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ shorter)))
    exact (listSize_le Rational.encodedLength _ _ value).trans (by
      simpa only [← Nat.add_assoc, Nat.reduceAdd] using Nat.add_le_add_left
        (Nat.mul_le_mul_right (3 + (8 + 4 * (bits * n))) count) 1)
  exact (listSize_le probabilityRowSize out _ rowSize).trans (by
    simpa only [← Nat.add_assoc, Nat.reduceAdd] using Nat.add_le_add_left
      (Nat.mul_le_mul_right (3 + (1 + n * (11 + 4 * (bits * n)))) rows) 1)

end TFNP.Polymatrix.NashConversion
