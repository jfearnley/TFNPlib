import TFNP.Reductions.OPDCToUniqueForwardEOPL.SliceBracket

/-!
# Replay and compare the midpoint results of one OPDC slice

The first differing result of two checked histories at the same slice and
round is already a duplicate fixed point of the queried lower slice. The
earlier results determine the bracket and therefore the query coordinate.
After a fixed point has been seen, each remaining round retains the same
point, so every slice can use a schedule with the same number of rounds.
-/

namespace TFNP.OPDC.SliceWalk

inductive SliceProgress where
  | search (bracket : Bracket)
  | solved (point : GridPoint)

def Bracket.accept (b : Bracket) (x : Instance) (i : Nat) (p : GridPoint) : SliceProgress :=
  match direction x i p with
  | .up => .search {b with lower := some p}
  | .down => .search {b with upper := some p}
  | .stay => .solved p

def queryCheck (b : Bracket) (x : Instance) (i : Nat) (suffix : List Nat) (p : GridPoint) : Bool :=
  b.left i+1 < b.right x i && gridCheck x p && fixedAt x i p &&
    (p.drop (i+1) == suffix) && (coord p i + 1 == b.mid x i)

theorem queryCheck_iff {b : Bracket} {x : Instance} {i : Nat} {suffix : List Nat} {p : GridPoint} :
    queryCheck b x i suffix p = true ↔
      b.left i+1 < b.right x i ∧ SlicePoint x i suffix p ∧ coord p i + 1 = b.mid x i := by
  simp only [queryCheck, Bool.and_eq_true, decide_eq_true_eq, gridCheck_iff, beq_iff_eq, SlicePoint]
  tauto

def replay (x : Instance) (i : Nat) (suffix : List Nat) : SliceProgress → List GridPoint → Option SliceProgress
  | state, [] => some state
  | .solved p, q :: tail =>
    if p == q then replay x i suffix (.solved p) tail else none
  | .search b, p :: tail =>
    if queryCheck b x i suffix p then replay x i suffix (b.accept x i p) tail else none

/-- Replay a history and compute its result in the last frame. -/
def replayAs {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (failure : α)
    (finish : SliceProgress → α) : SliceProgress → List GridPoint → α
  | state, [] => finish state
  | .solved p, q :: tail =>
    if p == q then replayAs x i suffix failure finish (.solved p) tail else failure
  | .search b, p :: tail =>
    if queryCheck b x i suffix p then replayAs x i suffix failure finish (b.accept x i p) tail else failure

theorem replayAs_eq {α : Type} (x : Instance) (i : Nat) (suffix : List Nat) (failure : α)
    (finish : SliceProgress → α) (state : SliceProgress) (log : List GridPoint) :
    replayAs x i suffix failure finish state log = (replay x i suffix state log).elim failure finish := by
  induction log generalizing state with
  | nil => rfl
  | cons point rest ih =>
    cases state with
    | solved p => by_cases same : p = point <;> simp [replay, replayAs, same, ih]
    | search b => by_cases good : queryCheck b x i suffix point = true <;> simp [replay, replayAs, good, ih]

theorem replay_append (x : Instance) (i : Nat) (suffix : List Nat) (state : SliceProgress)
    (left right : List GridPoint) : replay x i suffix state (left ++ right) =
      (replay x i suffix state left).bind (fun middle => replay x i suffix middle right) := by
  induction left generalizing state with
  | nil => rfl
  | cons p tail ih =>
    cases state with
    | solved anchor =>
      by_cases same : anchor = p <;> simp [replay, same, ih]
    | search b =>
      by_cases checked : queryCheck b x i suffix p = true <;> simp [replay, checked, ih]

private theorem replay_solved {x : Instance} {i : Nat} {suffix : List Nat} {p : GridPoint} {after : SliceProgress}
    {log : List GridPoint} (output : replay x i suffix (.solved p) log = some after) : after = .solved p := by
  induction log with
  | nil => exact (Option.some.inj output).symm
  | cons q tail ih =>
    by_cases same : p = q
    · exact ih (by simpa only [replay, beq_iff_eq, same, ↓reduceIte] using output)
    · simp [replay, same] at output

def SliceProgress.Checked (x : Instance) (i : Nat) (suffix : List Nat) : SliceProgress → Prop
  | .search b => b.Checked x i suffix
  | .solved p => SlicePoint x i suffix p ∧ direction x i p = .stay

theorem replay_checked {x : Instance} {i : Nat} {suffix : List Nat} {before after : SliceProgress}
    (checked : before.Checked x i suffix) {log : List GridPoint} (output : replay x i suffix before log = some after) :
    after.Checked x i suffix := by
  induction log generalizing before with
  | nil =>
    have eq : before = after := Option.some.inj output
    exact eq ▸ checked
  | cons p tail ih =>
    cases before with
    | solved q => rwa [replay_solved output]
    | search b =>
      by_cases a : queryCheck b x i suffix p = true
      · obtain ⟨wide, point, atMid⟩ := queryCheck_iff.mp a
        apply ih _ (by simpa only [replay, a, ↓reduceIte] using output)
        cases d : direction x i p with
        | down => simpa only [Bracket.accept, d, SliceProgress.Checked] using
            Bracket.setUpper_checked checked wide atMid point d
        | up => simpa only [Bracket.accept, d, SliceProgress.Checked] using
            Bracket.setLower_checked checked wide atMid point d
        | stay => simpa only [Bracket.accept, d, SliceProgress.Checked] using And.intro point d
      · simp [replay, a] at output

theorem replay_log_inGrid {x : Instance} {i : Nat} {suffix : List Nat} {before after : SliceProgress}
    (checked : before.Checked x i suffix) {log : List GridPoint} (output : replay x i suffix before log = some after) :
    ∀ p ∈ log, InGrid x p := by
  induction log generalizing before with
  | nil => simp
  | cons p tail ih =>
    cases before with
    | solved anchor =>
      by_cases same : anchor = p
      · subst anchor
        intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact checked.1.1
        · exact ih checked (by simpa [replay] using output) q later
      · simp [replay, same] at output
    | search b =>
      by_cases a : queryCheck b x i suffix p = true
      · obtain ⟨wide, point, atMid⟩ := queryCheck_iff.mp a
        have step : replay x i suffix (.search b) [p] = some (b.accept x i p) := by simp [replay, a]
        have accepted := replay_checked checked step
        intro q member
        rcases List.mem_cons.mp member with rfl | later
        · exact point.1
        · exact ih accepted (by simpa [replay, a] using output) q later
      · simp [replay, a] at output

/-- A search that uses its whole schedule has reduced the bracket to
adjacent endpoints. A solved trace returns its fixed point earlier. -/
theorem replay_exhausted {x : Instance} {i : Nat} {suffix : List Nat} {before after : Bracket}
    {log : List GridPoint} (checked : before.Checked x i suffix)
    (budget : before.right x i - before.left i ≤ 2 ^ log.length)
    (output : replay x i suffix (.search before) log = some (.search after)) :
    after.left i + 1 = after.right x i := by
  induction log generalizing before with
  | nil =>
    have eq : before = after := SliceProgress.search.inj (Option.some.inj output)
    subst before
    have ordered := checked.1
    simp only [List.length_nil, pow_zero] at budget
    omega
  | cons p tail ih =>
    by_cases accepted : queryCheck before x i suffix p = true
    · obtain ⟨wide, point, atMid⟩ := queryCheck_iff.mp accepted
      simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm (2^tail.length)] at budget
      simp only [replay, accepted, ↓reduceIte, Bracket.accept] at output
      cases d : direction x i p with
      | stay =>
        simp only [d] at output
        exact SliceProgress.noConfusion (replay_solved output)
      | down =>
        rw [d] at output
        apply ih (Bracket.setUpper_checked checked wide atMid point d) _ output
        have newRight : ({before with upper := some p} : Bracket).right x i = before.mid x i := atMid
        rw [newRight]
        change before.mid x i - before.left i ≤ _
        unfold Bracket.mid
        omega
      | up =>
        rw [d] at output
        apply ih (Bracket.setLower_checked checked wide atMid point d) _ output
        have newLeft : ({before with lower := some p} : Bracket).left i = before.mid x i := atMid
        rw [newLeft]
        change before.right x i - before.mid x i ≤ _
        unfold Bracket.mid
        omega
    · simp [replay, accepted] at output

def traceConflict (x : Instance) (i : Nat) : List GridPoint → List GridPoint → Answer
  | p :: ps, q :: qs => if p == q then traceConflict x i ps qs else duplicateAnswer x i p q
  | _, _ => .invalidInstance

theorem slicePoints_same_query {x : Instance} {i : Nat} {suffix : List Nat} {p q : GridPoint}
    (pOK : SlicePoint x i suffix p) (qOK : SlicePoint x i suffix q)
    (coordEq : coord p i = coord q i) : p.drop i = q.drop i := by
  by_cases bound : i < p.length
  · have qBound : i < q.length := (pOK.1.length_eq.trans qOK.1.length_eq.symm) ▸ bound
    have heads : p[i] = q[i] := by
      simpa only [coord, List.getElem?_eq_getElem bound, List.getElem?_eq_getElem qBound, Option.getD_some]
        using coordEq
    rw [List.drop_eq_getElem_cons bound, List.drop_eq_getElem_cons qBound, pOK.2.2, qOK.2.2, heads]
  · have notQ : q.length ≤ i := by
      rw [qOK.1.length_eq, ← pOK.1.length_eq]
      omega
    rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le notQ]

theorem traceConflict_correct {x : Instance} {i : Nat} {suffix : List Nat} {state a b : SliceProgress}
    (valid : x.valid = true) (bound : i ≤ x.bounds.length) {pLog qLog : List GridPoint}
    (pOK : replay x i suffix state pLog = some a) (qOK : replay x i suffix state qLog = some b)
    (lengths : pLog.length = qLog.length) (distinct : pLog ≠ qLog) : IsSolution x (traceConflict x i pLog qLog) := by
  induction pLog generalizing qLog state with
  | nil =>
    have empty : qLog = [] := List.length_eq_zero_iff.mp lengths.symm
    exact (distinct empty.symm).elim
  | cons p ps ih =>
    cases qLog with
    | nil => simp at lengths
    | cons q qs =>
      cases state with
      | solved anchor =>
        by_cases sameP : anchor = p
        · by_cases sameQ : anchor = q
          · subst anchor
            subst q
            simp only [traceConflict, beq_self_eq_true, ↓reduceIte]
            exact ih (by simpa only [replay, beq_self_eq_true, ↓reduceIte] using pOK)
              (by simpa only [replay, beq_self_eq_true, ↓reduceIte] using qOK)
              (Nat.succ.inj lengths) (fun eq => distinct (congrArg (List.cons p) eq))
          · simp [replay, sameQ] at qOK
        · simp [replay, sameP] at pOK
      | search bracket =>
        by_cases pCheck : queryCheck bracket x i suffix p = true
        · by_cases qCheck : queryCheck bracket x i suffix q = true
          · by_cases same : p = q
            · subst q
              simp only [traceConflict, beq_self_eq_true, ↓reduceIte]
              exact ih (by simpa only [replay, pCheck, ↓reduceIte] using pOK)
                (by simpa only [replay, qCheck, ↓reduceIte] using qOK)
                (Nat.succ.inj lengths) (fun eq => distinct (congrArg (List.cons p) eq))
            · obtain ⟨_, pv, pMid⟩ := queryCheck_iff.mp pCheck
              obtain ⟨_, qv, qMid⟩ := queryCheck_iff.mp qCheck
              have suffixEq := slicePoints_same_query pv qv (Nat.add_right_cancel (pMid.trans qMid.symm))
              have positive : 0 < i := by
                cases i with
                | zero => exact (same (by simpa using suffixEq)).elim
                | succ i => omega
              simpa only [traceConflict, beq_iff_eq, same, ↓reduceIte] using
                duplicateAnswer_correct valid pv.1 qv.1 positive bound pv.2.1 qv.2.1 suffixEq same
          · simp [replay, qCheck] at qOK
        · simp [replay, pCheck] at pOK

end TFNP.OPDC.SliceWalk
