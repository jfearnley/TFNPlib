import TFNP.Data.GraphicalGame.Basic
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith

/-! # Semantics and continuity of a graphical game's payoff tables -/

namespace TFNP.GraphicalGame

open Polymatrix (InUnit)

theorem probabilityAt_unit {p : Profile} (valid : p.all Polymatrix.Rational.probability = true) (i : Nat) :
    0 < (probabilityAt p i).denominator ∧ InUnit (probabilityAt p i).toRat :=
  Polymatrix.probabilityAt_unit p (List.all_eq_true.mp valid) i

theorem mix_pos {p a b : Rational} (hp : 0 < p.denominator) (ha : 0 < a.denominator)
    (hb : 0 < b.denominator) : 0 < (mix p a b).denominator :=
  Rational.addRaw_pos (Rational.mulRaw_pos (Rational.subRaw_pos (by decide) hp) ha)
    (Rational.mulRaw_pos hp hb)

theorem mix_toRat {p a b : Rational} (hp : 0 < p.denominator) (ha : 0 < a.denominator)
    (hb : 0 < b.denominator) : (mix p a b).toRat = (1 - p.toRat) * a.toRat + p.toRat * b.toRat := by
  unfold mix
  rw [Rational.addRaw_toRat
    (Rational.mulRaw_pos (Rational.subRaw_pos (by decide) hp) ha) (Rational.mulRaw_pos hp hb),
    Rational.mulRaw_toRat, Rational.mulRaw_toRat, Rational.subRaw_toRat (by decide) hp, Rational.toRat_one]

theorem PayoffTable.score_correct (table : PayoffTable) (ps : List Rational) (action : Bool)
    (valid : table.valid ps.length = true) (positive : ∀ p ∈ ps, 0 < p.denominator) :
    0 < (table.score ps action).denominator ∧
      (table.score ps action).toRat = table.value (ps.map Rational.toRat) action := by
  induction table generalizing ps with
  | leaf zero one =>
    cases ps with
    | nil =>
      simp only [List.length_nil, PayoffTable.valid, Bool.and_eq_true] at valid
      cases action
      · have hz := (Polymatrix.Rational.probability_iff zero).mp valid.1
        exact ⟨((Rational.valid_iff _).mp hz.1).1, rfl⟩
      · have ho := (Polymatrix.Rational.probability_iff one).mp valid.2
        exact ⟨((Rational.valid_iff _).mp ho.1).1, rfl⟩
    | cons p ps => simp [PayoffTable.valid] at valid
  | branch zero one ihZero ihOne =>
    cases ps with
    | nil => simp [PayoffTable.valid] at valid
    | cons p ps =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      have head := positive p List.mem_cons_self
      have tail q (hq : q ∈ ps) := positive q (List.mem_cons_of_mem p hq)
      have hz := ihZero ps valid.1 tail
      have ho := ihOne ps valid.2 tail
      refine ⟨mix_pos head hz.1 ho.1, ?_⟩
      simp only [PayoffTable.score, List.map_cons, PayoffTable.value]
      rw [mix_toRat head hz.1 ho.1, hz.2, ho.2]

theorem Player.score_correct (player : Player) (p : Profile) (action : Bool)
    (valid : player.table.valid player.neighbors.length = true)
    (mixed : p.all Polymatrix.Rational.probability = true) :
    0 < (player.score p action).denominator ∧
      (player.score p action).toRat = player.value (fun j => (probabilityAt p j).toRat) action := by
  unfold Player.score Player.value
  change _ ∧ _ = player.table.value
    (player.neighbors.map (Rational.toRat ∘ probabilityAt p)) action
  rw [← List.map_map]
  apply PayoffTable.score_correct
  · simpa only [List.length_map]
  · intro q member
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
    exact (probabilityAt_unit mixed j).1

private theorem convexCombination_unit {p a b : Rat}
    (hp : InUnit p) (ha : InUnit a) (hb : InUnit b) : InUnit ((1 - p) * a + p * b) := by
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) ha.1) (mul_nonneg hp.1 hb.1)
  · have left := mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hp.2)
    have right := mul_le_mul_of_nonneg_left hb.2 hp.1
    linarith

theorem PayoffTable.value_unit (table : PayoffTable) (ps : List Rat) (action : Bool)
    (valid : table.valid ps.length = true) (unit : ∀ p ∈ ps, InUnit p) :
    InUnit (table.value ps action) := by
  induction table generalizing ps with
  | leaf zero one =>
    cases ps with
    | nil =>
      simp only [List.length_nil, PayoffTable.valid, Bool.and_eq_true] at valid
      cases action
      · exact ((Polymatrix.Rational.probability_iff zero).mp valid.1).2
      · exact ((Polymatrix.Rational.probability_iff one).mp valid.2).2
    | cons p ps => simp [PayoffTable.valid] at valid
  | branch zero one ihZero ihOne =>
    cases ps with
    | nil => simp [PayoffTable.valid] at valid
    | cons p ps =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      have tail q (hq : q ∈ ps) := unit q (List.mem_cons_of_mem p hq)
      exact convexCombination_unit (unit p List.mem_cons_self)
        (ihZero ps valid.1 tail) (ihOne ps valid.2 tail)

private theorem convexCombination_sub (p q a b c d : Rat) :
    ((1 - p) * a + p * b) - ((1 - q) * c + q * d) =
      ((1 - p) * (a - c) + p * (b - d)) + (p - q) * (d - c) := by ring

private theorem abs_sub_le_one {c d : Rat} (hc : InUnit c) (hd : InUnit d) : |d - c| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨by simpa only [zero_sub] using sub_le_sub hd.1 hc.2,
    by simpa only [sub_zero] using sub_le_sub hd.2 hc.1⟩

private theorem scaled_abs_le {w x r : Rat} (weight : 0 ≤ w) (bound : |x| ≤ r) :
    |w * x| ≤ w * r := by
  rw [abs_mul, abs_of_nonneg weight]
  exact mul_le_mul_of_nonneg_left bound weight

set_option maxHeartbeats 1000000 in
private theorem convexCombination_difference {p q a b c d radius error : Rat}
    (hp : InUnit p) (hc : InUnit c) (hd : InUnit d)
    (left : |a - c| ≤ radius) (right : |b - d| ≤ radius) (mixing : |p - q| ≤ error) :
    |((1 - p) * a + p * b) - ((1 - q) * c + q * d)| ≤ radius + error := by
  rw [convexCombination_sub p q a b c d]
  let aTerm := (1 - p) * (a - c)
  let bTerm := p * (b - d)
  let mixTerm := (p - q) * (d - c)
  have first : |aTerm| ≤ (1 - p) * radius := scaled_abs_le (sub_nonneg.mpr hp.2) left
  have second : |bTerm| ≤ p * radius := scaled_abs_le hp.1 right
  have last : |mixTerm| ≤ error := by
    change |(p - q) * (d - c)| ≤ error
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_sub_le_one hc hd) (abs_nonneg (p - q))).trans
      (by simpa only [mul_one] using mixing)
  have weights : (1 - p) * radius + p * radius = radius := by ring
  have both : |aTerm + bTerm| ≤ radius := calc
    _ ≤ |aTerm| + |bTerm| := abs_add_le aTerm bTerm
    _ ≤ _ := weights ▸ add_le_add first second
  exact (abs_add_le (aTerm + bTerm) mixTerm).trans (add_le_add both last)

theorem PayoffTable.value_difference (table : PayoffTable) (action : Bool) {ps qs : List Rat}
    {error : Rat}
    (close : List.Forall₂ (fun p q => InUnit p ∧ InUnit q ∧ |p - q| ≤ error) ps qs)
    (valid : table.valid ps.length = true) :
    |table.value ps action - table.value qs action| ≤ ps.length * error := by
  induction table generalizing ps qs with
  | leaf zero one =>
    cases close with
    | nil => simp [PayoffTable.value]
    | cons h hs => simp [PayoffTable.valid] at valid
  | branch zero one ihZero ihOne =>
    cases close with
    | nil => simp [PayoffTable.valid] at valid
    | @cons p q ps qs h hs =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      have shape : ps.length = qs.length := hs.length_eq
      have qOnly : List.Forall₂ (fun q (_ : Rat) => InUnit q ∧ True) qs ps :=
        hs.flip.imp (fun _ _ pair => ⟨pair.2.1, trivial⟩)
      have unitQ := ((List.forall₂_and_left qs ps).mp qOnly).1
      have hz := ihZero hs valid.1
      have ho := ihOne hs valid.2
      have left := zero.value_unit qs action (shape ▸ valid.1) unitQ
      have right := one.value_unit qs action (shape ▸ valid.2) unitQ
      have diff := convexCombination_difference h.1 left right hz ho h.2.2
      simp only [PayoffTable.value, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

theorem Player.value_difference (player : Player) (p q : Nat → Rat) (action : Bool)
    {error : Rat}
    (close : ∀ j ∈ player.neighbors, InUnit (p j) ∧ InUnit (q j) ∧ |p j - q j| ≤ error)
    (valid : player.table.valid player.neighbors.length = true) :
    |player.value p action - player.value q action| ≤ player.neighbors.length * error := by
  have paired (xs : List Nat) (inside : ∀ j ∈ xs, j ∈ player.neighbors) :
      List.Forall₂ (fun a b => InUnit a ∧ InUnit b ∧ |a - b| ≤ error) (xs.map p) (xs.map q) := by
    induction xs with
    | nil => exact .nil
    | cons j rest ih =>
      exact .cons (close j (inside j List.mem_cons_self))
        (ih (fun k member => inside k (List.mem_cons_of_mem j member)))
  simpa only [Player.value, List.length_map] using
    player.table.value_difference action (paired player.neighbors (fun _ h => h))
      (by simpa only [List.length_map] using valid)

end TFNP.GraphicalGame
