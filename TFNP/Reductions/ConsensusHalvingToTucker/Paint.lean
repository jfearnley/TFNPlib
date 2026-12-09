import TFNP.Problems.ConsensusHalving
import TFNP.Data.Circuit.RationalTrace.Precision

/-!
# Prefix partitions for the reduction from Consensus Halving to Tucker

Apply signed prefixes of a binary mesh in coordinate order. A new prefix
overwrites the labels of all earlier prefixes on its interval. Keep the
ordered cut positions and the sign to the left of the first cut.

## References

Deligkas, Filos-Ratsikas and Hollender, proof of Proposition 3.2 in
[Two's Company, Three's a Crowd: Consensus-Halving for a Constant Number of Agents](https://arxiv.org/pdf/2007.15125#page=15).
-/

namespace TFNP.ConsensusHalving

open PTime.Encoding

structure PrefixPartition where
  firstSign : Bool
  cuts : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

def flipByParity (count : Nat) (sign : Bool) : Bool :=
  if count % 2 == 0 then sign else !sign

def PrefixPartition.paint (partition : PrefixPartition) (mesh : Nat) (command : Int) : PrefixPartition :=
  let endpoint := command.natAbs
  let sign := decide (0 ≤ command)
  if endpoint == 0 then partition
  else if mesh ≤ endpoint then ⟨sign, []⟩
  else
    let remaining := partition.cuts.filter fun x => endpoint < x
    let erased := partition.cuts.length - remaining.length
    let nextSign := flipByParity erased partition.firstSign
    ⟨sign, if nextSign == sign then remaining else endpoint :: remaining⟩

def prefixPartition (input : Nat × List Int) : PrefixPartition :=
  input.2.foldl (fun state command => state.paint input.1 command) ⟨true, []⟩

def prefixCuts (input : Nat × List Int) : List Rational :=
  (prefixPartition input).cuts.map fun k => ⟨Int.ofNat k, input.1⟩

def PrefixPartition.signAt (partition : PrefixPartition) (cell : Nat) : Bool :=
  flipByParity (partition.cuts.filter fun k => k ≤ cell).length partition.firstSign

private theorem flipByParity_add (a b : Nat) (sign : Bool) :
    flipByParity (a + b) sign = flipByParity b (flipByParity a sign) := by
  unfold flipByParity
  have residues := Nat.add_mod a b 2
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have total : (a + b) % 2 = 0 := by omega
    simp [ha, hb, total]
  · have total : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, total]
  · have total : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, total]
  · have total : (a + b) % 2 = 0 := by omega
    simp [ha, hb, total]

private theorem retained_length (cuts : List Nat) {endpoint cell : Nat} (before : endpoint ≤ cell) :
    let retained := cuts.filter (fun k => decide (endpoint < k))
    cuts.length - retained.length + (retained.filter fun k => decide (k ≤ cell)).length =
      (cuts.filter fun k => decide (k ≤ cell)).length := by
  induction cuts with
  | nil => rfl
  | cons k rest ih =>
    have size := List.length_filter_le (fun v => decide (endpoint < v)) rest
    by_cases h : endpoint < k
    · by_cases fits : k ≤ cell <;> simp [h, fits, List.length_cons] at ih ⊢ <;> omega
    · have fits : k ≤ cell := (Nat.le_of_not_gt h).trans before
      simp [h, fits, List.length_cons] at ih ⊢
      omega

private theorem retained_empty (cuts : List Nat) {endpoint cell : Nat} (after : cell < endpoint) :
    ((cuts.filter fun k => decide (endpoint < k)).filter fun k => decide (k ≤ cell)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro v h
  have upper := of_decide_eq_true (List.mem_filter.mp h).2
  have lower := of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp h).1).2
  omega

theorem PrefixPartition.paint_signAt (state : PrefixPartition) (mesh cell : Nat) (command : Int)
    (inside : cell < mesh) :
    (state.paint mesh command).signAt cell =
      if cell < command.natAbs then decide (0 ≤ command) else state.signAt cell := by
  unfold paint
  dsimp only
  split
  · rename_i zero
    simp only [beq_iff_eq] at zero
    simp [zero]
  · split
    · rename_i covers
      simp [inside.trans_le covers, signAt, flipByParity]
    · let endpoint := command.natAbs
      let remaining := state.cuts.filter fun k => decide (endpoint < k)
      let erased := state.cuts.length - remaining.length
      let inherited := flipByParity erased state.firstSign
      let sign := decide (0 ≤ command)
      change (PrefixPartition.mk sign (if inherited == sign then remaining else endpoint :: remaining)).signAt cell =
        if cell < endpoint then sign else state.signAt cell
      by_cases below : cell < endpoint
      · have empty := retained_empty state.cuts below
        split <;> simp [signAt, Nat.not_le_of_lt below, remaining, empty, flipByParity]
      · have through : endpoint ≤ cell := Nat.le_of_not_gt below
        have count : erased + (remaining.filter fun k => decide (k ≤ cell)).length =
            (state.cuts.filter fun k => decide (k ≤ cell)).length := retained_length state.cuts through
        have old : state.signAt cell = flipByParity (remaining.filter fun k => decide (k ≤ cell)).length inherited := by
          simp only [signAt, ← count, flipByParity_add, inherited]
        rw [ite_eq_right below, old]
        split
        · rename_i equal
          simp only [beq_iff_eq] at equal
          simp [signAt, equal]
        · rename_i unequal
          have flipped : (!sign) = inherited := by
            cases h : sign <;> cases i : inherited <;> simp_all
          have included : decide (endpoint ≤ cell) = true := decide_eq_true through
          simp only [signAt, List.filter_cons, included, ↓reduceIte, List.length_cons]
          rw [Nat.add_comm _ 1, flipByParity_add]
          change flipByParity _ (!sign) = flipByParity _ inherited
          rw [flipped]

private theorem abs_step {a b : Int} (ab : a ≤ b + 1) (ba : b ≤ a + 1) :
    a.natAbs ≤ b.natAbs + 1 ∧ b.natAbs ≤ a.natAbs + 1 := by
  have aim (x y : Nat) (h : (x : Int) ≤ (y : Int) + 1) : x ≤ y + 1 := by omega
  apply And.intro <;> apply aim
  all_goals
    by_cases pa : 0 ≤ a <;> by_cases pb : 0 ≤ b
    · rw [Int.natAbs_of_nonneg pa, Int.natAbs_of_nonneg pb]; omega
    · rw [Int.natAbs_of_nonneg pa, Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0)]; omega
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0), Int.natAbs_of_nonneg pb]; omega
    · rw [Int.ofNat_natAbs_of_nonpos (by omega : a ≤ 0), Int.ofNat_natAbs_of_nonpos (by omega : b ≤ 0)]; omega

theorem command_agrees_off_cell (a b : Int) (ab : a ≤ b + 1) (ba : b ≤ a + 1)
    (cell : Nat) (away : cell ≠ min a.natAbs b.natAbs) (sign : Bool) :
    (if cell < a.natAbs then decide (0 ≤ a) else sign) =
      (if cell < b.natAbs then decide (0 ≤ b) else sign) := by
  obtain ⟨al, bl⟩ := abs_step ab ba
  by_cases first : cell < a.natAbs <;> by_cases second : cell < b.natAbs
  · rw [ite_eq_left first, ite_eq_left second]
    have aHit : (cell : Int) < (a.natAbs : Int) := Int.ofNat_lt.mpr first
    have bHit : (cell : Int) < (b.natAbs : Int) := Int.ofNat_lt.mpr second
    by_cases pa : 0 ≤ a <;> by_cases pb : 0 ≤ b
    · simp [pa, pb]
    · rw [Int.natAbs_of_nonneg pa] at aHit
      omega
    · rw [Int.natAbs_of_nonneg pb] at bHit
      omega
    · simp [pa, pb]
  · have eq : cell = min a.natAbs b.natAbs := by
      rw [Nat.min_eq_right (by omega : b.natAbs ≤ a.natAbs)]
      omega
    exact False.elim (away eq)
  · have eq : cell = min a.natAbs b.natAbs := by
      rw [Nat.min_eq_left (by omega : a.natAbs ≤ b.natAbs)]
      omega
    exact False.elim (away eq)
  · simp [first, second]

theorem PrefixPartition.paired_commands_agree (mesh cell : Nat) (inside : cell < mesh)
    (pairs : List (Int × Int)) (left right : PrefixPartition) (same : left.signAt cell = right.signAt cell)
    (close : ∀ p ∈ pairs, p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1)
    (away : ∀ p ∈ pairs, cell ≠ min p.1.natAbs p.2.natAbs) :
    ((pairs.map Prod.fst).foldl (fun state command => state.paint mesh command) left).signAt cell =
    ((pairs.map Prod.snd).foldl (fun state command => state.paint mesh command) right).signAt cell := by
  induction pairs generalizing left right with
  | nil => exact same
  | cons p rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    refine ih _ _ ?_ (fun a h => close a (List.mem_cons_of_mem p h)) (fun a h => away a (List.mem_cons_of_mem p h))
    rw [paint_signAt left mesh cell p.1 inside, paint_signAt right mesh cell p.2 inside, same]
    have nearby := close p List.mem_cons_self
    exact command_agrees_off_cell p.1 p.2 nearby.1 nearby.2 cell (away p List.mem_cons_self) (right.signAt cell)

private theorem sign_negated {a : Int} (nonzero : a ≠ 0) : decide (0 ≤ -a) = !decide (0 ≤ a) := by
  by_cases h : 0 ≤ a <;> simp [h] <;> omega

private theorem paint_preserves_opposite (left right : PrefixPartition) (mesh cell : Nat) (command : Int)
    (inside : cell < mesh) (opposite : right.signAt cell = !left.signAt cell) :
    (right.paint mesh (-command)).signAt cell = !(left.paint mesh command).signAt cell := by
  rw [PrefixPartition.paint_signAt right mesh cell _ inside, PrefixPartition.paint_signAt left mesh cell _ inside]
  simp only [Int.natAbs_neg]
  split
  · rename_i hit
    have nonzero : command ≠ 0 := by intro h; simp [h] at hit
    exact sign_negated nonzero
  · exact opposite

theorem prefixPartition_negate_on_boundary (mesh cell : Nat) (commands : List Int) (inside : cell < mesh)
    (boundary : ∃ a ∈ commands, mesh ≤ a.natAbs) :
    (prefixPartition (mesh, commands.map Neg.neg)).signAt cell = !(prefixPartition (mesh, commands)).signAt cell := by
  obtain ⟨a, occurrence, spans⟩ := boundary
  obtain ⟨initial, rest, rfl⟩ := List.mem_iff_append.mp occurrence
  simp only [prefixPartition, List.map_append, List.map_cons, List.foldl_append, List.foldl_cons]
  have preserve (left right : PrefixPartition) (rest : List Int) (h : right.signAt cell = !left.signAt cell) :
      ((rest.map Neg.neg).foldl (fun s c => PrefixPartition.paint s mesh c) right).signAt cell =
        !((rest.foldl (fun s c => PrefixPartition.paint s mesh c) left).signAt cell) := by
    induction rest generalizing left right with
    | nil => exact h
    | cons p rest ih => exact ih _ _ (paint_preserves_opposite left right mesh cell p inside h)
  apply preserve
  rw [PrefixPartition.paint_signAt _ _ _ _ inside, PrefixPartition.paint_signAt _ _ _ _ inside]
  have hit := inside.trans_le spans
  simp only [Int.natAbs_neg, hit, ↓reduceIte]
  exact sign_negated (by intro h; simp [h] at hit)

theorem PrefixPartition.paint_length (state : PrefixPartition) (mesh : Nat) (command : Int) :
    (state.paint mesh command).cuts.length ≤ state.cuts.length + 1 := by
  unfold paint
  dsimp only
  split
  · omega
  · split
    · simp
    · dsimp only
      split
      · have h := List.length_filter_le (fun x => decide (command.natAbs < x)) state.cuts
        omega
      · rw [List.length_cons]
        exact Nat.succ_le_succ (List.length_filter_le ..)

theorem PrefixPartition.paint_ordered (state : PrefixPartition) (mesh : Nat) (command : Int)
    (order : state.cuts.Pairwise (· < ·)) : (state.paint mesh command).cuts.Pairwise (· < ·) := by
  unfold paint
  dsimp only
  split
  · exact order
  · split
    · exact .nil
    · dsimp only
      have retained := order.filter (fun x => decide (command.natAbs < x))
      split
      · exact retained
      · refine List.pairwise_cons.mpr ⟨?_, retained⟩
        intro x inside
        exact of_decide_eq_true (List.mem_filter.mp inside).2

theorem PrefixPartition.paint_inside (state : PrefixPartition) (mesh : Nat) (command : Int)
    (contained : ∀ p ∈ state.cuts, 0 < p ∧ p < mesh) :
    ∀ p ∈ (state.paint mesh command).cuts, 0 < p ∧ p < mesh := by
  unfold paint
  dsimp only
  split
  · exact contained
  · rename_i nonzero
    split
    · simp
    · rename_i below
      dsimp only
      split
      · intro p inside
        exact contained p (List.mem_filter.mp inside).1
      · intro p inside
        rcases List.mem_cons.mp inside with rfl | old
        · simp only [beq_iff_eq] at nonzero
          simpa using And.intro (Nat.pos_of_ne_zero nonzero) (Nat.lt_of_not_ge below)
        · exact contained p (List.mem_filter.mp old).1

theorem prefixPartition_length (mesh : Nat) (commands : List Int) :
    (prefixPartition (mesh, commands)).cuts.length ≤ commands.length := by
  have bound (state : PrefixPartition) (commands : List Int) :
      (commands.foldl (fun s c => PrefixPartition.paint s mesh c) state).cuts.length ≤
        state.cuts.length + commands.length := by
    induction commands generalizing state with
    | nil => simp
    | cons first rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have size := state.paint_length mesh first
      exact (ih (state.paint mesh first)).trans (by omega)
  simpa only [prefixPartition, List.length_nil, Nat.zero_add] using bound ⟨true, []⟩ commands

theorem prefixPartition_ordered (mesh : Nat) (commands : List Int) :
    (prefixPartition (mesh, commands)).cuts.Pairwise (· < ·) := by
  have invariant (state : PrefixPartition) (commands : List Int) (good : state.cuts.Pairwise (· < ·)) :
      (commands.foldl (fun s c => PrefixPartition.paint s mesh c) state).cuts.Pairwise (· < ·) := by
    induction commands generalizing state with
    | nil => exact good
    | cons first rest ih => exact ih _ (state.paint_ordered mesh first good)
  exact invariant ⟨true, []⟩ commands .nil

theorem prefixPartition_inside (mesh : Nat) (commands : List Int) :
    ∀ p ∈ (prefixPartition (mesh, commands)).cuts, 0 < p ∧ p < mesh := by
  have invariant (state : PrefixPartition) (commands : List Int)
      (good : ∀ p ∈ state.cuts, 0 < p ∧ p < mesh) :
      ∀ p ∈ (commands.foldl (fun s c => PrefixPartition.paint s mesh c) state).cuts, 0 < p ∧ p < mesh := by
    induction commands generalizing state with
    | nil => exact good
    | cons first rest ih => exact ih _ (state.paint_inside mesh first good)
  exact invariant ⟨true, []⟩ commands (by simp)

private theorem grid_le (mesh a b : Nat) (h : a ≤ b) :
    (⟨Int.ofNat a, mesh⟩ : Rational).le ⟨Int.ofNat b, mesh⟩ = true := by
  change decide ((a : Int) * (mesh : Int) ≤ (b : Int) * (mesh : Int)) = true
  exact decide_eq_true (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) (Int.natCast_nonneg _))

private theorem grid_one (mesh a : Nat) (h : a ≤ mesh) :
    (⟨Int.ofNat a, mesh⟩ : Rational).le Rational.one = true := by
  simp [Rational.le, Rational.one, h]

theorem prefixCuts_ordered (mesh : Nat) (positive : 0 < mesh) (commands : List Int) :
    orderedCuts Rational.zero (prefixCuts (mesh, commands)) = true := by
  have finite (points : List Nat) (left : Nat) (inside : left ≤ mesh)
      (sorted : points.Pairwise (· < ·)) (fits : ∀ p ∈ points, left ≤ p ∧ p ≤ mesh) :
      orderedCuts ⟨Int.ofNat left, mesh⟩ (points.map fun k => ⟨Int.ofNat k, mesh⟩) = true := by
    induction points generalizing left with
    | nil => exact grid_one mesh left inside
    | cons a rest ih =>
      have ha := fits a List.mem_cons_self
      obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
      have within : inInterval ⟨Int.ofNat a, mesh⟩ = true := by
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true positive, decide_eq_true (Int.natCast_nonneg a)⟩,
            grid_one mesh a ha.2⟩
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨within, grid_le _ _ _ ha.1⟩,
        ih a ha.2 tail (fun p hp => ⟨(first p hp).le, (fits p (List.mem_cons_of_mem _ hp)).2⟩)⟩
  cases mesh with
  | zero => omega
  | succ mesh =>
    have body := prefixPartition_ordered (mesh + 1) commands
    have inside := prefixPartition_inside (mesh + 1) commands
    have good := finite (prefixPartition (mesh + 1, commands)).cuts 0 (Nat.zero_le _) body
      (fun p h => ⟨Nat.zero_le _, (inside p h).2.le⟩)
    cases eq : (prefixPartition (mesh + 1, commands)).cuts with
    | nil => simp [prefixCuts, eq, orderedCuts, Rational.le, Rational.zero, Rational.one]
    | cons a tail =>
      rw [eq] at good
      simp only [prefixCuts, eq, List.map_cons, orderedCuts, Bool.and_eq_true] at good ⊢
      exact ⟨⟨good.1.1, by simp [Rational.le, Rational.zero]⟩, good.2⟩

theorem prefixCuts_count (mesh : Nat) (commands : List Int) :
    (prefixCuts (mesh, commands)).length ≤ commands.length := by
  simpa only [prefixCuts, List.length_map] using prefixPartition_length mesh commands

theorem agents_le_size (x : Instance) : x.agents.length ≤ x.size := by
  have count (as : List Agent) : as.length ≤ listEncodingSize agentSize as := by
    induction as with
    | nil => simp [listEncodingSize]
    | cons a rest ih => simp only [listEncodingSize, List.length_cons]; omega
  have h := count x.agents
  unfold Instance.size
  omega

theorem prefixCuts_fit (x : Instance) (mesh : Nat) (commands : List Int)
    (width : mesh ≤ 2 ^ (4 * x.size + 4)) (count : commands.length ≤ x.agents.length) :
    (Answer.cuts (prefixCuts (mesh, commands))).encodedLength ≤ x.cutoff := by
  let limit := 4 * x.size + 4
  have field (r : Rational) (h : r ∈ prefixCuts (mesh, commands)) : r.encodedLength ≤ 4 * limit + 8 := by
    obtain ⟨v, present, rfl⟩ := List.mem_map.mp h
    have small := (prefixPartition_inside mesh commands v present).2.le.trans width
    have vBits := RationalCircuit.bitCount_pow_bound v limit small
    have meshBits := RationalCircuit.bitCount_pow_bound mesh limit width
    change 4 + 2 * Rational.bitCount v + 2 * Rational.bitCount mesh ≤ _
    omega
  have length := listEncodingSize_bound Rational.encodedLength _ (4 * limit + 8) field
  have number := (prefixCuts_count mesh commands).trans (count.trans (agents_le_size x))
  have each := Nat.mul_le_mul_right (3 + (4 * limit + 8)) number
  have square : x.size + 1 ≤ (x.size + 1) * (x.size + 1) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x.size + 1) (Nat.succ_pos x.size)
  have fourth := Nat.mul_le_mul square square
  have expand : x.size * (3 + (4 * limit + 8)) = 16 * ((x.size + 1) * (x.size + 1)) - (5*x.size + 16) := by
    have eq : x.size * (3 + (4 * limit + 8)) + (5*x.size + 16) = 16 * ((x.size + 1) * (x.size + 1)) := by
      dsimp [limit]
      ring
    omega
  have cap : x.size * (3 + (4 * limit + 8)) ≤ 16 * ((x.size + 1) * (x.size + 1)) := by
    rw [expand]
    exact Nat.sub_le _ _
  have upper := each.trans cap
  change 3 + listEncodingSize Rational.encodedLength (prefixCuts (mesh, commands)) ≤
    128 * ((x.size + 1) * (x.size + 1)) * ((x.size + 1) * (x.size + 1))
  rw [Nat.mul_assoc]
  have pos : 1 ≤ (x.size + 1) * (x.size + 1) := (show 1 ≤ x.size + 1 by omega).trans square
  omega

ptime_compile prefixCuts

end TFNP.ConsensusHalving
