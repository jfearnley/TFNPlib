import TFNP.Reductions.LocalOptToCircuitFlip.Cost

/-! # Every one-bit local optimum decodes to a LocalOpt answer -/

namespace TFNP.LocalOptToCircuitFlip

open LocalOpt (unsigned unsigned_append)
open CircuitFlip (neighbors mem_neighbors_length)

private def pack (phase : Bool) (a b : Bits) : Bits :=
  if phase then true :: (b ++ a) else false :: (a ++ b)

private theorem parts (x : LocalOpt.Instance) (phase : Bool) (a b : Bits)
    (wa : a.length = x.next.inputWidth) (wb : b.length = x.next.inputWidth) :
    active (x, pack phase a b) = a ∧ inactive x (pack phase a b) = b := by
  have ta : (a ++ b).take x.next.inputWidth = a := by rw [← wa]; simp
  have tb : (b ++ a).take x.next.inputWidth = b := by rw [← wb]; simp
  have da : (b ++ a).drop x.next.inputWidth = a := by rw [← wb]; simp
  have db : (a ++ b).drop x.next.inputWidth = b := by rw [← wa]; simp
  cases phase <;> simp [pack, active, inactive, ta, tb, da, db]

private theorem packedProgram (x : LocalOpt.Instance) (valid : x.valid = true) (phase : Bool) (a b : Bits)
    (wa : a.length = x.next.inputWidth) (wb : b.length = x.next.inputWidth) :
    program (x, pack phase a b) = x.cost.eval a ++ mismatch b (x.next.eval a) := by
  obtain ⟨first, second⟩ := parts x phase a b wa wb
  simp only [program, first, second, valid, ↓reduceIte]

private theorem swap_neighbor (phase : Bool) (a b : Bits) :
    pack (!phase) b a ∈ neighbors (pack phase a b) := by
  cases phase <;> simp [pack, neighbors]

private theorem inactive_neighbor (phase : Bool) (a b c : Bits) (h : c ∈ neighbors b) :
    pack phase a c ∈ neighbors (pack phase a b) := by
  cases phase
  · have seen := neighbors_append_right a b c h
    simp [pack, neighbors, seen]
  · have seen := neighbors_append_left b a c h
    simp [pack, neighbors, seen]

private theorem successor_width (x : LocalOpt.Instance) (valid : x.valid = true) (a : Bits) :
    (x.next.eval a).length = x.next.inputWidth := by
  simp only [LocalOpt.Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact (x.next.eval_length a).trans valid.1.1.2.symm

private theorem packed_optimal (x : LocalOpt.Instance) (valid : x.valid = true) (phase : Bool) (a b : Bits)
    (wa : a.length = x.next.inputWidth) (wb : b.length = x.next.inputWidth)
    (noDecrease : ∀ w ∈ neighbors (pack phase a b), unsigned (program (x, pack phase a b)) ≤ unsigned (program (x, w))) :
    LocalOpt.costAt x a ≤ LocalOpt.costAt x (x.next.eval a) := by
  let s := x.next.eval a
  have ws : s.length = x.next.inputWidth := successor_width x valid a
  have bEq : b = s := by
    by_contra distinct
    obtain ⟨c, seen, lowers⟩ := mismatch_descent b s (wb.trans ws.symm) distinct
    change unsigned (mismatch c (x.next.eval a)) < unsigned (mismatch b (x.next.eval a)) at lowers
    have wc := (mem_neighbors_length seen).trans wb
    have forced := noDecrease _ (inactive_neighbor phase a b c seen)
    rw [packedProgram x valid phase a b wa wb, packedProgram x valid phase a c wa wc,
      unsigned_append, unsigned_append, mismatch_length _ _ (wb.trans ws.symm),
      mismatch_length _ _ (wc.trans ws.symm), wb, wc] at forced
    omega
  subst b
  by_contra no
  have less : unsigned (x.cost.eval (x.next.eval a)) < unsigned (x.cost.eval a) := Nat.lt_of_not_ge no
  have forced := noDecrease _ (swap_neighbor phase a (x.next.eval a))
  rw [packedProgram x valid phase a _ wa ws, packedProgram x valid (!phase) _ a ws wa] at forced
  have width : (mismatch a (x.next.eval (x.next.eval a))).length =
      (mismatch (x.next.eval a) (x.next.eval a)).length := by
    rw [mismatch_length _ _ (wa.trans (successor_width x valid _).symm), mismatch_length _ _ rfl, wa, ws]
  exact (Nat.not_lt_of_ge forced) (cost_append_lt width less)

theorem active_optimal (x : LocalOpt.Instance) (valid : x.valid = true) (v : Bits)
    (width : v.length = (inputAxes x).length)
    (optimal : ∀ w ∈ neighbors v, unsigned (program (x, v)) ≤ unsigned (program (x, w))) :
    LocalOpt.IsSolution x (.vertex (active (x, v))) := by
  cases v with
  | nil => simp [inputAxes] at width
  | cons phase v =>
    have vWidth : v.length = x.next.inputWidth + x.next.inputWidth := by
      simpa [inputAxes, BooleanCircuit.inputWidth] using Nat.succ.inj width
    let a := active (x, phase :: v)
    let b := inactive x (phase :: v)
    have takes : (v.take x.next.inputWidth).length = x.next.inputWidth := by
      rw [List.length_take, vWidth, Nat.min_eq_left (Nat.le_add_right ..)]
    have drops : (v.drop x.next.inputWidth).length = x.next.inputWidth := by
      rw [List.length_drop, vWidth]; omega
    have wa : a.length = x.next.inputWidth := by
      cases phase
      · simpa [a, active] using takes
      · simpa [a, active] using drops
    have wb : b.length = x.next.inputWidth := by
      cases phase
      · simpa [b, inactive] using drops
      · simpa [b, inactive] using takes
    have eq : pack phase a b = phase :: v := by
      cases phase <;> simp [pack, a, b, active, inactive, List.take_append_drop]
    have descent := packed_optimal x valid phase a b wa wb (by simpa only [eq] using optimal)
    simpa [LocalOpt.IsSolution, LocalOpt.check, valid, wa, a] using descent

end TFNP.LocalOptToCircuitFlip
