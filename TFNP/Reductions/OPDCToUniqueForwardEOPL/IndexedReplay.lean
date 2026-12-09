import TFNP.Reductions.OPDCToUniqueForwardEOPL.SliceTrace

/-! # Replay with indices into a read-only query history -/

namespace TFNP.OPDC.SliceWalk

inductive ReplayIndex where
  | bracket (lower upper : Option Nat)
  | solved (point : Nat)

def ReplayIndex.restore (log : List GridPoint) : ReplayIndex → SliceProgress
  | .bracket lower upper => .search ⟨lower.bind (log[·]?), upper.bind (log[·]?)⟩
  | .solved pos => .solved (log[pos]?.getD [])

def ReplayIndex.mark (lower upper : Option Nat) (axis position : Nat) (x : Instance) (p : GridPoint) : ReplayIndex :=
  match direction x axis p with
  | .up => .bracket (some position) upper
  | .down => .bracket lower (some position)
  | .stay => .solved position

def replayIndexedAs {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) : ReplayIndex → List (GridPoint × Nat) → α
  | index, [] => finish (index.restore log)
  | .solved anchor, (p, _) :: tail =>
    if log[anchor]?.getD [] == p then replayIndexedAs x i suffix log failure finish (.solved anchor) tail else failure
  | .bracket lower upper, (p, position) :: tail =>
    let bracket : Bracket := ⟨lower.bind (log[·]?), upper.bind (log[·]?)⟩
    if queryCheck bracket x i suffix p then
      replayIndexedAs x i suffix log failure finish (ReplayIndex.mark lower upper i position x p) tail
    else failure

private theorem ReplayIndex.restore_mark {log : List GridPoint} {x : Instance} {i position : Nat} {p : GridPoint}
    (found : log[position]? = some p) (lower upper : Option Nat) :
    (ReplayIndex.mark lower upper i position x p).restore log =
      (⟨lower.bind (log[·]?), upper.bind (log[·]?)⟩ : Bracket).accept x i p := by
  cases d : direction x i p <;> simp [ReplayIndex.mark, ReplayIndex.restore, Bracket.accept, found, d]

theorem replayIndexedAs_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) (index : ReplayIndex) (entries : List (GridPoint × Nat))
    (correct : ∀ p j, (p, j) ∈ entries → log[j]? = some p) :
    replayIndexedAs x i suffix log failure finish index entries =
      replayAs x i suffix failure finish (index.restore log) (entries.map Prod.fst) := by
  induction entries generalizing index with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨p, j⟩ := entry
    have tailOK (q : GridPoint) (k : Nat) (mem : (q, k) ∈ tail) := correct q k (List.mem_cons_of_mem _ mem)
    cases index with
    | solved anchor =>
      simp only [replayIndexedAs, List.map_cons, ReplayIndex.restore, replayAs]
      split
      · rename_i same
        simpa only [ReplayIndex.restore, beq_iff_eq.mp same] using ih (.solved anchor) tailOK
      · rfl
    | bracket lower upper =>
      have found := correct p j List.mem_cons_self
      simp only [replayIndexedAs, List.map_cons, ReplayIndex.restore, replayAs]
      split
      · rw [ih _ tailOK, ReplayIndex.restore_mark found]
      · rfl

def replayIndexed {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) : α :=
  replayIndexedAs x i suffix log failure finish (.bracket none none) log.zipIdx

theorem replayIndexed_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) :
    replayIndexed x i suffix log failure finish = replayAs x i suffix failure finish (.search .initial) log := by
  rw [replayIndexed, replayIndexedAs_eq x i suffix log failure finish _ _
    (fun p j mem => List.mk_mem_zipIdx_iff_getElem?.mp mem), List.zipIdx_map_fst]
  rfl

/-- A register contains zero or one plus an index into the read-only log. -/
def replaySlot (index : Nat) : Option Nat := if index == 0 then none else some (index - 1)

private def replayIndexOfSlots (lower upper solved : Nat) : ReplayIndex :=
  if solved == 0 then .bracket (replaySlot lower) (replaySlot upper) else .solved (solved - 1)

def replaySlotsAs {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) (lower upper solved : Nat) : List (GridPoint × Nat) → α
  | [] => finish ((replayIndexOfSlots lower upper solved).restore log)
  | (p, position) :: tail =>
    if solved == 0 then
      let bracket : Bracket := ⟨(replaySlot lower).bind (log[·]?), (replaySlot upper).bind (log[·]?)⟩
      if queryCheck bracket x i suffix p then
        match direction x i p with
        | .up => replaySlotsAs x i suffix log failure finish (position + 1) upper 0 tail
        | .down => replaySlotsAs x i suffix log failure finish lower (position + 1) 0 tail
        | .stay => replaySlotsAs x i suffix log failure finish 0 0 (position + 1) tail
      else failure
    else if log[solved - 1]?.getD [] == p then
      replaySlotsAs x i suffix log failure finish lower upper solved tail
    else failure

theorem replaySlotsAs_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) (lower upper solved : Nat) (entries : List (GridPoint × Nat)) :
    replaySlotsAs x i suffix log failure finish lower upper solved entries =
      replayIndexedAs x i suffix log failure finish (replayIndexOfSlots lower upper solved) entries := by
  induction entries generalizing lower upper solved with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨p, position⟩ := entry
    by_cases atBracket : solved = 0
    · subst solved
      simp only [replaySlotsAs, replayIndexOfSlots, beq_self_eq_true, ↓reduceIte, replayIndexedAs]
      split
      · cases move : direction x i p <;> simp [move, ReplayIndex.mark, ih, replayIndexOfSlots, replaySlot]
      · rfl
    · simp only [replaySlotsAs, replayIndexOfSlots, beq_false_of_ne atBracket, Bool.false_eq_true, ↓reduceIte, replayIndexedAs]
      split
      · simp [ih, replayIndexOfSlots, atBracket]
      · rfl

def replayRegisters {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) (failure : α)
    (finish : SliceProgress → α) : α := replaySlotsAs x i suffix log failure finish 0 0 0 log.zipIdx

theorem replayRegisters_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) (failure : α)
    (finish : SliceProgress → α) :
    replayRegisters x i suffix log failure finish = replayAs x i suffix failure finish (.search .initial) log := by
  rw [replayRegisters, replaySlotsAs_eq]
  exact replayIndexed_eq x i suffix log failure finish

abbrev ReplayRegisters := Nat × Nat × Nat

def ReplayRegisters.restore (log : List GridPoint) (state : ReplayRegisters) : SliceProgress :=
  (replayIndexOfSlots state.1 state.2.1 state.2.2).restore log

/-- Report the final register values without copying the query log. -/
def collectReplayWith {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : ReplayRegisters → α) (lower upper solved : Nat) : List (GridPoint × Nat) → α
  | [] => finish (lower, upper, solved)
  | (p, position) :: tail =>
    if solved == 0 then
      let bracket : Bracket := ⟨(replaySlot lower).bind (log[·]?), (replaySlot upper).bind (log[·]?)⟩
      if queryCheck bracket x i suffix p then
        match direction x i p with
        | .up => collectReplayWith x i suffix log failure finish (position + 1) upper 0 tail
        | .down => collectReplayWith x i suffix log failure finish lower (position + 1) 0 tail
        | .stay => collectReplayWith x i suffix log failure finish 0 0 (position + 1) tail
      else failure
    else if log[solved - 1]?.getD [] == p then collectReplayWith x i suffix log failure finish lower upper solved tail
    else failure

def collectReplay (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (lower upper solved : Nat) (entries : List (GridPoint × Nat)) : Option ReplayRegisters :=
  collectReplayWith x i suffix log none some lower upper solved entries

theorem collectReplayWith_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : ReplayRegisters → α) (lower upper solved : Nat) (entries : List (GridPoint × Nat)) :
    collectReplayWith x i suffix log failure finish lower upper solved entries =
      (match collectReplay x i suffix log lower upper solved entries with
      | none => failure
      | some state => finish state) := by
  unfold collectReplay
  induction entries generalizing lower upper solved with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨p, position⟩ := entry
    simp only [collectReplayWith]
    split
    · split
      · cases direction x i p <;> apply ih
      · rfl
    · split
      · apply ih
      · rfl

theorem collectReplay_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) (lower upper solved : Nat) (entries : List (GridPoint × Nat)) :
    (match collectReplay x i suffix log lower upper solved entries with
      | none => failure
      | some state => finish (state.restore log)) = replaySlotsAs x i suffix log failure finish lower upper solved entries := by
  induction entries generalizing lower upper solved with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨p, pos⟩ := entry
    by_cases searching : solved == 0
    · simp only [collectReplay, collectReplayWith, replaySlotsAs, ite_eq_left searching]
      let bracket : Bracket := ⟨(replaySlot lower).bind (log[·]?), (replaySlot upper).bind (log[·]?)⟩
      by_cases good : queryCheck bracket x i suffix p = true
      · have current := good
        dsimp only [bracket] at current
        simp only [ite_eq_left current]
        cases direction x i p <;> exact ih _ _ _
      · have current := good
        dsimp only [bracket] at current
        simp only [ite_eq_right current]
    · simp only [collectReplay, collectReplayWith, replaySlotsAs, ite_eq_right searching]
      by_cases good : (log[solved - 1]?.getD [] == p) = true
      · simp only [ite_eq_left good]
        exact ih _ _ _
      · simp only [ite_eq_right good]

def readReplayRegisters (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Option ReplayRegisters :=
  collectReplay x i suffix log 0 0 0 log.zipIdx

private theorem collectReplay_bounded (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (entries : List (GridPoint × Nat)) (lower upper solved limit : Nat)
    (initial : lower ≤ limit ∧ upper ≤ limit ∧ solved ≤ limit)
    (within : ∀ entry ∈ entries, entry.2 < limit) (registers : ReplayRegisters)
    (found : collectReplay x i suffix log lower upper solved entries = some registers) :
    registers.1 ≤ limit ∧ registers.2.1 ≤ limit ∧ registers.2.2 ≤ limit := by
  induction entries generalizing lower upper solved with
  | nil =>
    obtain rfl := Option.some.inj found
    exact initial
  | cons entry tail ih =>
    obtain ⟨p, position⟩ := entry
    have next : position + 1 ≤ limit := within _ List.mem_cons_self
    have later (entry : GridPoint × Nat) (mem : entry ∈ tail) := within entry (List.mem_cons_of_mem _ mem)
    simp only [collectReplay, collectReplayWith] at found
    split at found
    · split at found
      · cases move : direction x i p with
        | up =>
          rw [move] at found
          exact ih _ _ _ ⟨next, initial.2.1, Nat.zero_le _⟩ later found
        | down =>
          rw [move] at found
          exact ih _ _ _ ⟨initial.1, next, Nat.zero_le _⟩ later found
        | stay =>
          rw [move] at found
          exact ih _ _ _ ⟨Nat.zero_le _, Nat.zero_le _, next⟩ later found
      · contradiction
    · split at found
      · exact ih _ _ _ initial later found
      · contradiction

theorem readReplayRegisters_bounded (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    ∀ registers, readReplayRegisters x i suffix log = some registers →
      registers.1 ≤ log.length ∧ registers.2.1 ≤ log.length ∧ registers.2.2 ≤ log.length := by
  intro registers found
  apply collectReplay_bounded x i suffix log log.zipIdx 0 0 0 log.length
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ _ registers found
  rintro ⟨point, position⟩ member
  exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp member)).1

ptime_source_postcondition readReplayRegisters using readReplayRegisters_bounded

def packReplayRegisters (base : Nat) (registers : ReplayRegisters) : Nat :=
  1 + (registers.1 + base * (registers.2.1 + base * registers.2.2))

def unpackReplayRegisters (base code : Nat) : ReplayRegisters :=
  let payload := code - 1
  let rest := payload / base
  (payload % base, rest % base, rest / base)

theorem unpack_packReplayRegisters (base : Nat) (registers : ReplayRegisters)
    (low : registers.1 < base) (high : registers.2.1 < base) :
    unpackReplayRegisters base (packReplayRegisters base registers) = registers := by
  have pos : 0 < base := Nat.zero_lt_of_lt low
  rcases registers with ⟨lower, upper, solved⟩
  simp only [unpackReplayRegisters, packReplayRegisters, Nat.add_sub_cancel_left,
    Nat.add_mul_div_left _ _ pos, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt low, Nat.div_eq_of_lt high,
    Nat.mod_eq_of_lt low, Nat.mod_eq_of_lt high, Nat.zero_add]

/-- Zero denotes an invalid history. The other codes store three log indices in radix `log.length + 1`. -/
def readReplayCode (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) : Nat :=
  collectReplayWith x i suffix log 0 (packReplayRegisters (log.length + 1)) 0 0 0 log.zipIdx

theorem readReplayCode_eq (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    readReplayCode x i suffix log = (readReplayRegisters x i suffix log).elim 0 (packReplayRegisters (log.length + 1)) := by
  rw [readReplayCode, collectReplayWith_eq]
  change (match readReplayRegisters x i suffix log with
    | none => 0
    | some state => packReplayRegisters (log.length + 1) state) = _
  cases readReplayRegisters x i suffix log <;> rfl

theorem readReplayCode_le (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint) :
    readReplayCode x i suffix log ≤ (log.length + 1)^3 := by
  rw [readReplayCode_eq]
  cases found : readReplayRegisters x i suffix log with
  | none => exact Nat.zero_le _
  | some registers =>
    obtain ⟨low, high, solved⟩ := readReplayRegisters_bounded x i suffix log registers found
    let n := log.length
    change packReplayRegisters (n + 1) registers ≤ (n + 1)^3
    calc
      packReplayRegisters (n + 1) registers ≤ 1 + (n + (n + 1) * (n + (n + 1) * n)) := by
        exact Nat.add_le_add_left (Nat.add_le_add low (Nat.mul_le_mul_left _ (Nat.add_le_add high (Nat.mul_le_mul_left _ solved)))) 1
      _ = (n + 1)^3 := by ring

ptime_source_postcondition readReplayCode using readReplayCode_le

def replayPacked {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) : α :=
  let code := readReplayCode x i suffix log
  if code == 0 then failure else finish ((unpackReplayRegisters (log.length + 1) code).restore log)

theorem readReplayRegisters_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) :
    (match readReplayRegisters x i suffix log with
      | none => failure
      | some state => finish (state.restore log)) = replayAs x i suffix failure finish (.search .initial) log :=
  (collectReplay_eq x i suffix log failure finish 0 0 0 log.zipIdx).trans (replayRegisters_eq x i suffix log failure finish)

theorem replayPacked_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (log : List GridPoint)
    (failure : α) (finish : SliceProgress → α) :
    replayPacked x i suffix log failure finish = replayAs x i suffix failure finish (.search .initial) log := by
  rw [replayPacked, readReplayCode_eq, ← readReplayRegisters_eq x i suffix log failure finish]
  cases found : readReplayRegisters x i suffix log with
  | none => rfl
  | some registers =>
    obtain ⟨low, high, _⟩ := readReplayRegisters_bounded x i suffix log registers found
    let base := log.length + 1
    change (if packReplayRegisters base registers == 0 then failure
      else finish ((unpackReplayRegisters base (packReplayRegisters base registers)).restore log)) =
        finish (registers.restore log)
    have nonzero : packReplayRegisters (log.length + 1) registers ≠ 0 := by
      unfold packReplayRegisters
      omega
    rw [ite_eq_right (fun zero => nonzero (beq_iff_eq.mp zero)),
      unpack_packReplayRegisters base registers (Nat.lt_succ_of_le low) (Nat.lt_succ_of_le high)]

end TFNP.OPDC.SliceWalk
