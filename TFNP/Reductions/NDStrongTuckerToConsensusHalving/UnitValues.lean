import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Geometry
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.GateBalance

/-! # Signed values on the construction's unit intervals -/

namespace TFNP.NDStrongTucker

open ConsensusHalving

def clipUnit (left cut : Rat) : Rat := min 1 (max 0 (cut - left))

def signedIncrements (start : Rat) (positive : Bool) : List Rat → Rat
  | [] => 0
  | next :: rest => signValue positive * (next - start) + signedIncrements next (!positive) rest

def signedUnit (position : Nat) (cuts : List Rat) : Rat :=
  signedIncrements 0 true ((cuts.map (clipUnit position)) ++ [1])

theorem signedIncrements_append (start : Rat) (positive : Bool) (before after : List Rat) :
    signedIncrements start positive (before ++ after) = signedIncrements start positive before +
      signedIncrements (before.getLastD start) (if before.length % 2 = 0 then positive else !positive) after := by
  induction before generalizing start positive with
  | nil => simp [signedIncrements]
  | cons point rest ih =>
    rw [List.cons_append, signedIncrements, signedIncrements, ih]
    have tailSign : (if rest.length % 2 = 0 then !positive else !(!positive)) =
        (if (point :: rest).length % 2 = 0 then positive else !positive) := by
      simp only [List.length_cons]
      by_cases even : rest.length % 2 = 0
      · have odd : (rest.length + 1) % 2 ≠ 0 := by omega
        simp [even, odd]
      · have even' : (rest.length + 1) % 2 = 0 := by omega
        simp [even, even']
    rw [tailSign]
    rw [List.getLastD_cons, add_assoc]

theorem signedIncrements_replicate (value : Rat) (positive : Bool) (n : Nat) :
    signedIncrements value positive (List.replicate n value) = 0 := by
  induction n generalizing positive with
  | zero => rfl
  | succ n ih => simp [signedIncrements, List.replicate_succ, ih]

private theorem signedIncrements_abs (start upper : Rat) (positive : Bool) (ends : List Rat)
    (bounded : ∀ t ∈ start :: ends, t ≤ upper) (sorted : (start :: ends).Pairwise (· ≤ ·)) :
    |signedIncrements start positive ends| ≤ upper - start := by
  induction ends generalizing start positive with
  | nil => simpa [signedIncrements] using sub_nonneg.mpr (bounded start List.mem_cons_self)
  | cons next tail ih =>
    have low := (List.pairwise_cons.mp sorted).1 next List.mem_cons_self
    have ordered := (List.pairwise_cons.mp sorted).2
    have nextBound (t : Rat) (mem : t ∈ next :: tail) : t ≤ upper := bounded t (List.mem_cons_of_mem _ mem)
    have head : |signValue positive * (next - start)| = next - start := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr low)]
      cases positive <;> simp [signValue]
    simp only [signedIncrements]
    apply (abs_add_le ..).trans
    rw [head]
    linarith [ih next (!positive) nextBound ordered]

private theorem last_repeated (n : Nat) (value : Rat) : (List.replicate n value).getLastD value = value := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.getLastD_cons, ih]

theorem clipUnit_before {position cut : Rat} (before : cut ≤ position) : clipUnit position cut = 0 := by
  simp [clipUnit, max_eq_left (sub_nonpos.mpr before)]

theorem clipUnit_after {position cut : Rat} (after : position + 1 ≤ cut) : clipUnit position cut = 1 := by
  have above : 1 ≤ cut - position := by linarith
  exact min_eq_left (above.trans (le_max_right _ _))

theorem signedUnit_bounds (position : Nat) (cuts : List Rat) (ordered : cuts.Pairwise (· ≤ ·)) :
    -1 ≤ signedUnit position cuts ∧ signedUnit position cuts ≤ 1 := by
  let points := cuts.map (clipUnit position)
  have inUnit (t : Rat) : 0 ≤ clipUnit position t ∧ clipUnit position t ≤ 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have pointsOrdered : points.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr (ordered.imp _)
    intro a b le
    exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right le _))
  have pointsBounds : ∀ p ∈ points, 0 ≤ p ∧ p ≤ 1 := by
    intro p mem
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp mem
    exact inUnit t
  have sorted : ((0 : Rat) :: points ++ [1]).Pairwise (· ≤ ·) := by
    rw [List.cons_append, List.pairwise_cons, List.pairwise_append]
    constructor
    · intro p mem
      rcases List.mem_append.mp mem with earlier | last
      · exact (pointsBounds p earlier).1
      · simpa only [List.mem_singleton.mp last] using (by norm_num : (0 : Rat) ≤ 1)
    · exact ⟨pointsOrdered, by simp, fun p hp q hq => (List.mem_singleton.mp hq).symm ▸ (pointsBounds p hp).2⟩
  have bounded (p : Rat) (mem : p ∈ (0 : Rat) :: (points ++ [1])) : p ≤ 1 := by
    rcases List.mem_cons.mp mem with h | h
    · rw [h]
      norm_num
    · rcases List.mem_append.mp h with earlier | last
      · exact (pointsBounds p earlier).2
      · exact (List.mem_singleton.mp last).symm ▸ le_rfl
  have h := signedIncrements_abs 0 1 true (points ++ [1]) bounded sorted
  exact abs_le.mp (by simpa only [signedUnit, sub_zero, points] using h)

private theorem mapped_clips (position : Rat) (before after : List Rat)
    (left : ∀ t ∈ before, t ≤ position) (right : ∀ t ∈ after, position + 1 ≤ t) :
    before.map (clipUnit position) = List.replicate before.length 0 ∧
      after.map (clipUnit position) = List.replicate after.length 1 := by
  constructor
  · exact List.eq_replicate_iff.mpr ⟨List.length_map _, by
      simp only [List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact clipUnit_before (left t ht)⟩
  · exact List.eq_replicate_iff.mpr ⟨List.length_map _, by
      simp only [List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact clipUnit_after (right t ht)⟩

theorem signedUnit_noCut (position : Nat) (before after : List Rat)
    (left : ∀ t ∈ before, t ≤ position) (right : ∀ t ∈ after, (position : Rat) + 1 ≤ t) :
    signedUnit position (before ++ after) = signValue (before.length % 2 == 0) := by
  obtain ⟨lo, hi⟩ := mapped_clips position before after left right
  simp only [signedUnit, List.map_append, lo, hi, List.append_assoc, signedIncrements_append 0 true,
    signedIncrements_replicate, zero_add, List.length_replicate, last_repeated]
  rw [← List.replicate_succ', List.replicate_succ, signedIncrements, signedIncrements_replicate]
  simp [signValue]

theorem splitCutsAtGap (cuts : List Rat) (left right : Rat) (ordered : cuts.Pairwise (· ≤ ·))
    (gap : ∀ t ∈ cuts, ¬ (left < t ∧ t < right)) :
    ∃ before after, cuts = before ++ after ∧ (∀ t ∈ before, t ≤ left) ∧ (∀ t ∈ after, right ≤ t) := by
  induction cuts with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons first rest ih =>
    have ⟨order, restOrdered⟩ := List.pairwise_cons.mp ordered
    by_cases firstBefore : first ≤ left
    · obtain ⟨before, after, eq, lo, hi⟩ := ih restOrdered (fun t mem => gap t (List.mem_cons_of_mem _ mem))
      exact ⟨first :: before, after, congrArg (first :: ·) eq,
        fun t h => (List.mem_cons.mp h).elim (fun same => same ▸ firstBefore) (lo t), hi⟩
    · have past : right ≤ first := le_of_not_gt fun h => gap first List.mem_cons_self ⟨lt_of_not_ge firstBefore, h⟩
      exact ⟨[], first :: rest, rfl, by simp,
        fun t h => (List.mem_cons.mp h).elim (fun same => same ▸ past) (fun mem => past.trans (order t mem))⟩

theorem splitSingleCut (cuts : List Rat) (left right : Rat) (ordered : cuts.Pairwise (· ≤ ·))
    (one : cuts.countP (fun p => left < p && p < right) = 1) :
    ∃ before cut after, cuts = before ++ cut :: after ∧ left < cut ∧ cut < right ∧
      (∀ p ∈ before, p ≤ left) ∧ (∀ p ∈ after, right ≤ p) := by
  induction cuts with
  | nil => simp at one
  | cons first rest ih =>
    obtain ⟨firstOrder, restOrdered⟩ := List.pairwise_cons.mp ordered
    by_cases early : first ≤ left
    · have tailOne : rest.countP (fun p => left < p && p < right) = 1 := by
        simpa [not_lt_of_ge early] using one
      obtain ⟨before, cut, after, eq, lo, hi, beforeBound, afterBound⟩ := ih restOrdered tailOne
      exact ⟨first :: before, cut, after, congrArg (first :: ·) eq, lo, hi,
        fun p mem => (List.mem_cons.mp mem).elim (fun same => same ▸ early) (beforeBound p), afterBound⟩
    · have firstAbove := lt_of_not_ge early
      by_cases firstBelow : first < right
      · have rem : rest.countP (fun p => left < p && p < right) = 0 := by
          have headPass : (decide (left < first) && decide (first < right)) = true := by
            simp [firstAbove, firstBelow]
          simpa only [List.countP_cons, headPass, ↓reduceIte, Nat.add_one, Nat.succ_inj] using one
        exact ⟨[], first, rest, rfl, firstAbove, firstBelow, by simp, fun p mem => by
          have absent := List.countP_eq_zero.mp rem p mem
          simp [firstAbove.trans_le (firstOrder p mem), not_lt] at absent
          exact absent⟩
      · have past := le_of_not_gt firstBelow
        have empty : (first :: rest).countP (fun p => left < p && p < right) = 0 := by
          apply List.countP_eq_zero.mpr
          intro p mem
          have late : right ≤ p := (List.mem_cons.mp mem).elim (fun eq => eq ▸ past) (fun h => past.trans (firstOrder p h))
          simp [not_lt_of_ge late]
        omega

theorem signedUnit_oneCut (position : Nat) (before after : List Rat) (cut : Rat)
    (left : ∀ t ∈ before, t ≤ position) (right : ∀ t ∈ after, (position : Rat) + 1 ≤ t) :
    signedUnit position (before ++ cut :: after) = signValue (before.length % 2 == 0) * unitDifference position cut := by
  obtain ⟨lo, hi⟩ := mapped_clips position before after left right
  simp only [signedUnit, List.map_append, List.map_cons, lo, hi, List.append_assoc,
    signedIncrements_append 0 true, signedIncrements_replicate, zero_add, List.length_replicate, last_repeated]
  rw [List.cons_append, ← List.replicate_succ', List.replicate_succ, signedIncrements, signedIncrements,
    signedIncrements_replicate]
  unfold unitDifference clipUnit
  split <;> simp_all [signValue] <;> ring

theorem Layout.unitBlock_primitive {layout : Layout} (positive : 0 < layout.length)
    (position numerator denominator : Nat) (point : Rat) :
    (layout.unitBlock position numerator denominator).primitive point =
      ((numerator : Rat) / denominator) * clipUnit position (point * layout.length) := by
  let scale : Rat := layout.length
  have scalePos : 0 < scale := by dsimp [scale]; exact_mod_cast positive
  have scaleNe := ne_of_gt scalePos
  have clip_eq : max 0 (min (point * scale) ((position : Rat) + 1) - position) =
      clipUnit position (point * scale) := by
    rw [← min_sub_sub_right, add_sub_cancel_left, clipUnit]
    by_cases inside : point * scale - position ≤ 1
    · rw [min_eq_left inside, min_eq_right (max_le (by norm_num) inside)]
    · have past := le_of_not_ge inside
      have lower : 0 ≤ point * scale - position := (by norm_num : (0 : Rat) ≤ 1).trans past
      rw [min_eq_right past, max_eq_right (by norm_num : (0 : Rat) ≤ 1), max_eq_right lower, min_eq_left past]
  have normalized : max 0 (min point ((position + 1 : Rat) / scale) - (position : Rat) / scale) =
      clipUnit position (point * scale) / scale := by
    calc
      _ = max (0 / scale) ((min (point * scale) ((position : Rat) + 1) - position) / scale) := by
        rw [zero_div, sub_div, ← min_div_div_right scalePos.le, mul_div_cancel_right₀ _ scaleNe]
      _ = _ := by rw [max_div_div_right scalePos.le, clip_eq]
  let block := layout.unitBlock position numerator denominator
  have right : block.right.toRat = (position + 1 : Rat) / scale := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock, scale]
  have left : block.left.toRat = (position : Rat) / scale := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock, scale]
  have mass : block.density.toRat = (numerator : Rat) * scale / denominator := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock, scale]
  change block.primitive point = (numerator : Rat) / denominator * clipUnit position (point * scale)
  rw [Block.primitive, right, left, mass, normalized]
  calc
    _ = (clipUnit position (point * scale) / scale * scale) * ((numerator : Rat) / denominator) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ scaleNe, mul_comm]

private theorem unitBlock_alternating (layout : Layout) (position numerator denominator : Nat)
    (within : position < layout.length) (density : 0 < denominator) (start : Rational) (positive : Bool)
    (ends : List Rational) (startPos : 0 < start.denominator)
    (endsPos : ∀ point ∈ ends, 0 < point.denominator)
    (ordered : (start :: ends).Pairwise (fun a b => a.toRat ≤ b.toRat)) :
    alternatingValue [layout.unitBlock position numerator denominator] start positive ends =
      ((numerator : Rat) / denominator) * signedIncrements (clipUnit position (start.toRat * layout.length)) positive
        (ends.map fun q => clipUnit position (q.toRat * layout.length)) := by
  let block := layout.unitBlock position numerator denominator
  have valid : ([block] : Agent).all Block.valid = true := by simp [block, layout.unitBlock_valid within density]
  have interval_eq (left right : Rational) (lp : 0 < left.denominator) (rp : 0 < right.denominator)
      (order : left.toRat ≤ right.toRat) : (valueOn [block] left right).toRat =
        (numerator : Rat) / denominator *
          (clipUnit position (right.toRat * layout.length) - clipUnit position (left.toRat * layout.length)) := by
    rw [valueOn_semantics [block] valid lp rp order]
    simp only [agentPrimitive, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, block,
      layout.unitBlock_primitive within.pos]
    ring
  induction ends generalizing start positive with
  | nil => simp [alternatingValue, signedIncrements]
  | cons right rest ih =>
    have rightPos := endsPos right List.mem_cons_self
    have firstOrder := (List.pairwise_cons.mp ordered).1 right List.mem_cons_self
    have interval := interval_eq start right startPos rightPos firstOrder
    dsimp only [block] at interval
    simp only [alternatingValue, List.map_cons, signedIncrements, interval,
      ih right (!positive) rightPos (fun p mem => endsPos p (List.mem_cons_of_mem _ mem)) (List.pairwise_cons.mp ordered).2]
    cases positive <;> simp [signValue] <;> ring

theorem Layout.unitBlock_difference (layout : Layout) (position numerator denominator : Nat)
    (within : position < layout.length) (density : 0 < denominator) (cuts : List Rational)
    (ordered : orderedCuts Rational.zero cuts = true) :
    (difference [layout.unitBlock position numerator denominator] cuts).toRat =
      ((numerator : Rat) / denominator) * signedUnit position (cuts.map fun p => p.toRat * layout.length) := by
  obtain ⟨den, order⟩ := orderedCuts_semantics (by decide : 0 < Rational.zero.denominator) ordered
  have valid : ([layout.unitBlock position numerator denominator] : Agent).all Block.valid = true := by
    simp [layout.unitBlock_valid within density]
  have one : Rational.one.toRat = 1 := by decide
  have zero : clipUnit position (Rational.zero.toRat * layout.length) = 0 := by
    apply clipUnit_before
    simp [Rational.toRat_zero]
  have last : clipUnit position (Rational.one.toRat * layout.length) = 1 := by
    apply clipUnit_after
    rw [one, one_mul]
    exact_mod_cast within
  rw [(difference_semantics _ cuts valid (fun p mem => den p (List.mem_append_left _ mem))).2,
    unitBlock_alternating layout position numerator denominator within density _ _ _ (by decide) den order]
  simp only [zero, List.map_append, List.map_cons, List.map_nil, last, signedUnit, List.map_map]
  rfl

end TFNP.NDStrongTucker
