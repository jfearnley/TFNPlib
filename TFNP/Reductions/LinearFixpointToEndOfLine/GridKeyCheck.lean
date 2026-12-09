import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyMoves

/-! # Executable chamber test for grid keys -/

namespace TFNP.Kuhn

def GridKey.checkOrder (key : GridKey) : Bool :=
  key.order.length == key.origin.length &&
    (List.range key.origin.length).all key.order.contains

private theorem GridKey.checkOrder_spec (key : GridKey) :
    key.checkOrder = true ↔ key.order.Perm (List.range key.origin.length) := by
  simp only [checkOrder, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨length, covers⟩
    obtain ⟨other, perm, sub⟩ := List.subperm_iff.mp
      (List.subperm_of_subset List.nodup_range covers)
    have size := perm.length_eq
    have same := sub.eq_of_length (by rw [size, List.length_range, length])
    exact perm.symm.trans (same ▸ List.Perm.refl (List.range key.origin.length))
  · intro perm
    exact ⟨by simpa only [List.length_range] using perm.length_eq, fun k h => perm.mem_iff.mpr h⟩

def GridKey.orderedPair (key : GridKey) (i j : Nat) : Bool :=
  if i < j then
    let a := key.origin[i]?.getD 0
    let b := key.origin[j]?.getD 0
    decide (a ≤ b) && (a != b || decide (key.order.idxOf j < key.order.idxOf i))
  else true

def GridKey.checkChamber (key : GridKey) (side : Nat) : Bool :=
  key.origin.all (· < side) &&
    (List.range key.origin.length).all (fun i => (List.range key.origin.length).all (key.orderedPair i))

private theorem GridKey.checkChamber_spec (key : GridKey) (side : Nat)
    (perm : key.order.Perm (List.range key.origin.length)) :
    key.checkChamber side = true ↔ (key.simplex perm).InChamber side := by
  simp only [checkChamber, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  let s := key.simplex perm
  have origin (i : Fin key.origin.length) :
      (key.origin[i.val]?.getD 0 : Int) = s.origin i := by
    rw [List.getElem?_eq_getElem i.isLt, Option.getD_some]
    rfl
  have indices (i : Fin key.origin.length) :
      key.order.idxOf i.val = (s.order.symm i).val := rfl
  have pair (i j : Fin key.origin.length) (lt : i < j) :
      key.orderedPair i.val j.val = true ↔ s.origin i ≤ s.origin j ∧
        (s.origin i = s.origin j → s.order.symm j < s.order.symm i) := by
    simp only [orderedPair, ite_eq_left (show i.val < j.val from lt), Bool.and_eq_true,
      Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq]
    rw [indices, indices]
    rw [← origin, ← origin]
    norm_cast
    tauto
  constructor
  · rintro ⟨upper, pairs⟩
    refine ⟨fun i => Int.natCast_nonneg _, fun i => ?_, fun i j h => ?_, fun {i j} h same => ?_⟩
    · have inside := upper _ (List.getElem_mem i.isLt)
      change (key.origin[i.val] : Int) < (side : Int)
      exact_mod_cast inside
    · by_cases same : i = j
      · subst j
        exact le_rfl
      · exact ((pair i j (lt_of_le_of_ne h same)).mp (pairs _ i.isLt _ j.isLt)).1
    · exact ((pair i j h).mp (pairs _ i.isLt _ j.isLt)).2 same
  · intro chamber
    refine ⟨fun x inOrigin => ?_, fun i hi j hj => ?_⟩
    · obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp inOrigin
      subst x
      have h : (key.origin[i] : Int) < (side : Int) := chamber.upper ⟨i,hi⟩
      exact_mod_cast h
    · by_cases lt : i < j
      · exact (pair ⟨i,hi⟩ ⟨j,hj⟩ lt).mpr ⟨chamber.sorted lt.le, chamber.tiedOrder lt⟩
      · simp [orderedPair, lt]

def GridKey.check (input : GridKey × Nat × Nat) : Bool :=
  let (key,height,side) := input
  decide (key.origin.length ≤ height) && key.checkOrder && key.checkChamber side

theorem GridKey.check_spec (key : GridKey) (height side : Nat) :
    GridKey.check (key,height,side) = true ↔ (key.decode height side).isSome = true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, checkOrder_spec]
  rw [decode]
  by_cases within : key.origin.length ≤ height
  · rw [dite_eq_left within]
    by_cases perm : key.order.Perm (List.range key.origin.length)
    · rw [dite_eq_left perm]
      simp only [checkChamber_spec _ _ perm, within, perm, true_and]
      split <;> simp_all
    · simp [perm]
  · simp [within]

ptime_compile GridKey.check

end TFNP.Kuhn
