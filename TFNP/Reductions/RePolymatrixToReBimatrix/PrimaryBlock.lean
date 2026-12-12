import TFNP.Reductions.RePolymatrixToReBimatrix.Construction

/-!
# Sparsity of the primary-primary block

For a fixed action, each nonzero payoff comes from a distinct incident
directed matrix. A diagonal or antidiagonal matrix contributes at most
one nonzero payoff at the fixed action. The two directed degree bounds
therefore give the two row and column bounds used in Appendix B.1.
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix

private theorem side_nodup (x : RestrictedPolymatrixWSNE.GameData) (c : Bool) :
    (side x c).Nodup := List.nodup_range.filter _

private theorem side_player (x : RestrictedPolymatrixWSNE.GameData) (c : Bool) (i a : Nat)
    (found : (side x c)[i]? = some a) : a < x.game.players.length :=
  List.mem_range.mp (List.mem_filter.mp (List.mem_of_getElem? found)).1

private theorem primary_form {n : Nat} {a : Move} (h : a ∈ primaryMoves n) :
    ∃ i bit, a = .primary i bit ∧ i < n := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨i, false, rfl, List.mem_range.mp hi⟩
  · exact ⟨i, true, rfl, List.mem_range.mp hi⟩

private theorem primary_nodup (n : Nat) : (primaryMoves n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => by simp, ?_⟩
  refine List.nodup_range.imp ?_
  intro i j distinct
  apply List.disjoint_left.mpr
  intro a hi hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with h | h <;> simp_all

theorem matrixBetween_allowed (x : RePolymatrix.Instance) (owner neighbor : Option Nat) :
    matrixBetween x.val.game.edges owner neighbor = Matrix₂.zero ∨
      RePolymatrix.AllowedMatrix (matrixBetween x.val.game.edges owner neighbor) := by
  cases owner <;> cases neighbor <;> simp only [matrixBetween, eq_self, true_or]
  rename_i a b
  cases found : x.val.game.edges.find? (fun e => e.left == a && e.right == b) with
  | none => exact Or.inl rfl
  | some e =>
    exact Or.inr (x.property.2.1 e (List.mem_of_find?_eq_some found)).2.1

theorem primary_small (x : RePolymatrix.Instance) (owner neighbor : Option Nat) (a b : Bool) :
    ReBimatrix.SmallPayoff ((matrixBetween x.val.game.edges owner neighbor).entry a b) := by
  rcases matrixBetween_allowed x owner neighbor with zero | allowed
  · rw [zero]
    cases a <;> cases b <;> exact Or.inl rfl
  · exact allowed.1 a b

private theorem matrixBetween_diagonal (x : RePolymatrix.Instance) (owner neighbor : Option Nat) :
    let m := matrixBetween x.val.game.edges owner neighbor
    (m.zeroOne = Rational.zero ∧ m.oneZero = Rational.zero) ∨
      (m.zeroZero = Rational.zero ∧ m.oneOne = Rational.zero) := by
  rcases matrixBetween_allowed x owner neighbor with zero | allowed
  · exact Or.inl ⟨congrArg Matrix₂.zeroOne zero, congrArg Matrix₂.oneZero zero⟩
  · exact allowed.2.1

private theorem primary_row_one_bit (x : RePolymatrix.Instance) (owner neighbor : Option Nat) (a : Bool) :
    let m := matrixBetween x.val.game.edges owner neighbor
    (m.entry a false).numerator = 0 ∨ (m.entry a true).numerator = 0 := by
  rcases matrixBetween_diagonal x owner neighbor with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · cases a <;> simp [Matrix₂.entry, h01, h10, Rational.zero]
  · cases a <;> simp [Matrix₂.entry, h00, h11, Rational.zero]

private theorem primary_col_one_bit (x : RePolymatrix.Instance) (owner neighbor : Option Nat) (b : Bool) :
    let m := matrixBetween x.val.game.edges owner neighbor
    (m.entry false b).numerator = 0 ∨ (m.entry true b).numerator = 0 := by
  rcases matrixBetween_diagonal x owner neighbor with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · cases b <;> simp [Matrix₂.entry, h01, h10, Rational.zero]
  · cases b <;> simp [Matrix₂.entry, h00, h11, Rational.zero]

/-- A nonzero lookup supplies an arc with the recorded endpoints. -/
theorem matrixBetween_arc (edges : List Edge₂) (owner neighbor : Option Nat)
    (nonzero : matrixBetween edges owner neighbor ≠ Matrix₂.zero) :
    ∃ e ∈ edges, owner = some e.left ∧ neighbor = some e.right ∧
      matrixBetween edges owner neighbor = e.leftPayoff := by
  cases owner <;> cases neighbor <;> simp only [matrixBetween] at nonzero ⊢
  all_goals try exact (nonzero rfl).elim
  rename_i i j
  cases found : edges.find? (fun e => e.left == i && e.right == j) with
  | none => exact (nonzero (by rw [found])).elim
  | some e =>
    have matchPair := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at matchPair
    exact ⟨e, List.mem_of_find?_eq_some found, congrArg some matchPair.1.symm,
      congrArg some matchPair.2.symm, rfl⟩

private theorem primary_arc (x : RePolymatrix.Instance) (owner neighbor : Option Nat) (a b : Bool)
    (nonzero : ((matrixBetween x.val.game.edges owner neighbor).entry a b).numerator ≠ 0) :
    ∃ e ∈ x.val.game.edges, owner = some e.left ∧ neighbor = some e.right := by
  have matrixNonzero : matrixBetween x.val.game.edges owner neighbor ≠ Matrix₂.zero := by
    intro zero
    apply nonzero
    rw [zero]
    cases a <;> cases b <;> rfl
  obtain ⟨e, member, left, right, _⟩ := matrixBetween_arc _ _ _ matrixNonzero
  exact ⟨e, member, left, right⟩

private theorem count_primary_le (n : Nat) (f : Move → Rational) (players candidates : List Nat)
    (distinct : players.Nodup)
    (found : ∀ i a, (f (.primary i a)).numerator ≠ 0 → ∃ v ∈ candidates, players[i]? = some v)
    (oneBit : ∀ i, (f (.primary i false)).numerator = 0 ∨ (f (.primary i true)).numerator = 0) :
    ReBimatrix.nonzeroCount ((primaryMoves n).map f) ≤ candidates.length := by
  let used := (primaryMoves n).filter fun a => (f a).numerator != 0
  let key := fun a : Move => players[a.index]?.getD 0
  have proof (a : Move) (ha : a ∈ used) :
      ∃ i bit, a = .primary i bit ∧ (f a).numerator ≠ 0 ∧ ∃ v ∈ candidates, players[i]? = some v := by
    have mem := List.mem_filter.mp ha
    have nonzero := bne_iff_ne.mp mem.2
    obtain ⟨i, bit, same, _⟩ := primary_form mem.1
    exact ⟨i, bit, same, nonzero, found i bit (same ▸ nonzero)⟩
  have unique : (used.map key).Nodup := by
    apply List.Nodup.map_on _ ((primary_nodup n).filter _)
    intro a ha b hb same
    obtain ⟨i, s, rfl, nzI, u, _, readI⟩ := proof a ha
    obtain ⟨j, t, rfl, nzJ, v, _, readJ⟩ := proof b hb
    have value : u = v := by simpa only [key, Move.index, readI, readJ, Option.getD_some] using same
    have bound : i < players.length := by
      by_contra! outside
      rw [List.getElem?_eq_none outside] at readI
      contradiction
    have eq : i = j := (distinct.getElem?_inj bound).mp (readI.trans ((congrArg some value).trans readJ.symm))
    subst j
    cases s <;> cases t <;> first
      | rfl
      | rcases oneBit i with zero | zero
        · exact (by first | exact (nzI zero).elim | exact (nzJ zero).elim)
        · exact (by first | exact (nzI zero).elim | exact (nzJ zero).elim)
  have subset : used.map key ⊆ candidates := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨i, s, rfl, _, u, hu, read⟩ := proof a ha
    simpa only [key, Move.index, read, Option.getD_some] using hu
  have length := unique.length_le_of_subset subset
  rw [ReBimatrix.nonzeroCount, List.countP_map, List.countP_eq_length_filter]
  simpa only [List.length_map, Function.comp_def, used] using length

private def incomingPlayers (edges : List Edge₂) (owner : Option Nat) : List Nat :=
  (edges.filter fun e => some e.left == owner).map Edge₂.right

private theorem incomingPlayers_length (x : RePolymatrix.Instance) (which : Bool) (i : Nat) :
    (incomingPlayers x.val.game.edges (side x.val which)[i]?).length ≤ 2 := by
  let owner := (side x.val which)[i]?
  change (incomingPlayers x.val.game.edges owner).length ≤ 2
  unfold incomingPlayers
  rw [List.length_map]
  cases who : owner with
  | none => simp
  | some v =>
    have range := side_player x.val which i v who
    have bound := (x.property.2.2.2 v range).1
    simpa only [who, Option.some_beq_some, ← List.countP_eq_length_filter, RePolymatrix.inDegree] using bound

/-- Primary indices with a nonzero incoming matrix for this player. -/
def primaryNeighbors (x : RestrictedPolymatrixWSNE.GameData) (which : Bool) (i : Nat) : List Nat :=
  (List.range (sideSize x)).filter fun j =>
    decide (matrixBetween x.game.edges (side x which)[i]? (side x (!which))[j]? ≠ Matrix₂.zero)

theorem primaryNeighbors_length (x : RePolymatrix.Instance) (which : Bool) (i : Nat) :
    (primaryNeighbors x.val which i).length ≤ 2 := by
  let owner := (side x.val which)[i]?
  let players := side x.val (!which)
  let candidates := incomingPlayers x.val.game.edges owner
  let indices := primaryNeighbors x.val which i
  let player := fun j : Nat => players[j]?.getD 0
  have found (j : Nat) (inside : j ∈ indices) :
      ∃ v ∈ candidates, players[j]? = some v := by
    have nonzero : matrixBetween x.val.game.edges owner players[j]? ≠ Matrix₂.zero :=
      of_decide_eq_true (List.mem_filter.mp inside).2
    obtain ⟨e, member, left, right, _⟩ := matrixBetween_arc _ _ _ nonzero
    exact ⟨e.right, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨member, by simp [left]⟩, rfl⟩, right⟩
  have distinct : (indices.map player).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro j hj k hk same
    obtain ⟨v, _, readJ⟩ := found j hj
    obtain ⟨w, _, readK⟩ := found k hk
    have value : v = w := by simpa only [player, readJ, readK, Option.getD_some] using same
    have bound := (List.getElem?_eq_some_iff.mp readJ).choose
    exact ((side_nodup _ _).getElem?_inj bound).mp
      (readJ.trans ((congrArg some value).trans readK.symm))
  have included : indices.map player ⊆ candidates := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, read⟩ := found j hj
    simpa only [player, read, Option.getD_some] using hu
  exact (by simpa only [List.length_map] using distinct.length_le_of_subset included :
    indices.length ≤ candidates.length).trans
    (incomingPlayers_length x which i)

/-- At most two nonzero primary payoffs in any row at a fixed own action. -/
theorem primary_row_count (x : RePolymatrix.Instance) (n i : Nat) (a which : Bool) :
    ReBimatrix.nonzeroCount ((primaryMoves n).map
      (payoff n 0 (side x.val which) (side x.val (!which)) x.val.game.edges (.primary i a))) ≤ 2 := by
  let owners := side x.val which
  let neighbors := side x.val (!which)
  let owner := owners[i]?
  let candidates := incomingPlayers x.val.game.edges owner
  refine (count_primary_le n _ neighbors candidates (side_nodup _ _) ?_ ?_).trans
    (incomingPlayers_length x which i)
  · intro j b h
    obtain ⟨e, member, own, other⟩ := primary_arc x owner neighbors[j]? a b h
    exact ⟨e.right, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨member, by simp [own]⟩, rfl⟩, other⟩
  · intro j
    exact primary_row_one_bit x owner neighbors[j]? a

/-- At most two nonzero primary payoffs in any column at a fixed opponent action. -/
theorem primary_col_count (x : RePolymatrix.Instance) (n j : Nat) (b which : Bool) :
    ReBimatrix.nonzeroCount ((primaryMoves n).map
      (fun m => payoff n 0 (side x.val which) (side x.val (!which)) x.val.game.edges m (.primary j b))) ≤ 2 := by
  let owners := side x.val which
  let neighbors := side x.val (!which)
  let neighbor := neighbors[j]?
  let candidates := ((x.val.game.edges.filter fun e => some e.right == neighbor).map Edge₂.left)
  have enough : candidates.length ≤ 2 := by
    unfold candidates
    rw [List.length_map]
    cases who : neighbor with
    | none => simp
    | some v =>
      have range := side_player x.val (!which) j v who
      have bound := (x.property.2.2.2 v range).2
      simpa only [who, Option.some_beq_some, ← List.countP_eq_length_filter, RePolymatrix.outDegree] using bound
  refine (count_primary_le n _ owners candidates (side_nodup _ _) ?_ ?_).trans enough
  · intro i a h
    obtain ⟨e, member, own, other⟩ := primary_arc x owners[i]? neighbor a b h
    exact ⟨e.left, List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨member, by simp [other]⟩, rfl⟩, own⟩
  · intro i
    exact primary_col_one_bit x owners[i]? neighbor b

end TFNP.RePolymatrixToReBimatrix
