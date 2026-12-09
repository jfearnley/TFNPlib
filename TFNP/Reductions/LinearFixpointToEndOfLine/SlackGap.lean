import TFNP.Data.Finite
import TFNP.Data.RationalOrder
import TFNP.Data.Rational

/-!
# Separating nearly tight inequalities from the other rows

Between successive powers of a fixed amplification factor, there is an
interval that contains none of the finitely many slacks. The empty band
separates the rows used as equalities from those with enough slack to
tolerate the correction.
-/

namespace TFNP.LinearFixpoint

/-- Among one more multiplicative bands than slack values, one band is empty. -/
theorem exists_slack_gap (slacks : List Rat) (base factor : Rat)
    (positive : 0 < base) (grows : 1 < factor) :
    ∃ k ≤ slacks.length, ∀ s ∈ slacks, s ≤ base * factor ^ k ∨ base * factor ^ (k + 1) < s := by
  classical
  let boundary (i : Nat) := base * factor ^ i
  have monotone : Monotone boundary := by
    intro a b hab
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ grows.le hab) positive.le
  by_contra! missing
  have chooseIndex (k : Fin (slacks.length + 1)) :
      ∃ j : Fin slacks.length, boundary k < slacks[j] ∧ slacks[j] ≤ boundary (k.val + 1) := by
    obtain ⟨s, present, lower, upper⟩ := missing k.val (Nat.le_of_lt_succ k.isLt)
    obtain ⟨j, valid, value⟩ := List.mem_iff_getElem.mp present
    refine ⟨⟨j, valid⟩, ?_, ?_⟩
    · exact value.symm ▸ lower
    · exact value.symm ▸ upper
  choose index chosen using chooseIndex
  have ordered (i j : Fin (slacks.length + 1)) (same : index i = index j) : i.val ≤ j.val := by
    by_contra! reverse
    have lower := (chosen i).1
    have upper := (chosen j).2
    rw [same] at lower
    exact (not_lt_of_ge (upper.trans (monotone (Nat.succ_le_of_lt reverse)))) lower
  have injective : Function.Injective index := by
    intro i j same
    exact Fin.ext (Nat.le_antisymm (ordered i j same) (ordered j i same.symm))
  have sizes := Fintype.card_le_of_injective index injective
  simp only [Fintype.card_fin, Nat.succ_le_iff, Nat.lt_irrefl] at sizes

structure SlackBand where
  lower : Rational
  upper : Rational
  deriving Repr, PTime.Encoding.BinaryEncoding

private def SlackBand.clear (band : SlackBand) (slacks : List Rational) : Bool :=
  slacks.all fun s => s.le band.lower || !(s.le band.upper)

private def findBand (slacks : List Rational) : List SlackBand → Option SlackBand
  | [] => none
  | band :: rest => if band.clear slacks then some band else findBand slacks rest

/-- Search the supplied bands in order and return the first empty one. -/
def firstEmptyBand (input : List Rational × List SlackBand) : Option SlackBand := findBand input.1 input.2

private theorem clear_iff (band : SlackBand) (slacks : List Rational)
    (lower : band.lower.valid = true) (upper : band.upper.valid = true)
    (canonical : ∀ s ∈ slacks, s.valid = true) :
    band.clear slacks = true ↔ ∀ s ∈ slacks, s.toRat ≤ band.lower.toRat ∨ band.upper.toRat < s.toRat := by
  simp only [SlackBand.clear, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  apply forall_congr'
  intro s
  apply forall_congr'
  intro h
  rw [Rational.le_iff _ _ (canonical s h) lower]
  have right : s.le band.upper = false ↔ band.upper.toRat < s.toRat := by
    rw [← not_le, ← Rational.le_iff _ _ (canonical s h) upper]
    cases s.le band.upper <;> decide
  rw [right]

private theorem findBand_ok (slacks : List Rational) (bands : List SlackBand) :
    (∀ b, findBand slacks bands = some b → b ∈ bands ∧ b.clear slacks = true) ∧
      (findBand slacks bands = none → ∀ b ∈ bands, b.clear slacks = false) := by
  induction bands with
  | nil => simp [findBand]
  | cons b bands ih =>
    cases h : b.clear slacks with
    | false =>
      simp only [findBand, h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun q eq => ⟨List.mem_cons_of_mem b (ih.1 q eq).1, (ih.1 q eq).2⟩,
        fun eq q member => (List.mem_cons.mp member).elim (fun eq => eq.symm ▸ h) (ih.2 eq q)⟩
    | true =>
      simp only [findBand, h, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_implies, and_true]
      rintro q rfl
      exact ⟨List.mem_cons_self .., h⟩

theorem firstEmptyBand_sound (slacks : List Rational) (bands : List SlackBand)
    (canonical : ∀ s ∈ slacks, s.valid = true)
    (bandValid : ∀ b ∈ bands, b.lower.valid = true ∧ b.upper.valid = true)
    {band : SlackBand} (found : firstEmptyBand (slacks, bands) = some band) :
    band ∈ bands ∧ ∀ s ∈ slacks, s.toRat ≤ band.lower.toRat ∨ band.upper.toRat < s.toRat := by
  have spect := (findBand_ok slacks bands).1 band found
  have valid := bandValid band spect.1
  exact ⟨spect.1, (clear_iff band slacks valid.1 valid.2 canonical).mp spect.2⟩

theorem firstEmptyBand_exists (slacks : List Rational) (bands : List SlackBand)
    (canonical : ∀ s ∈ slacks, s.valid = true)
    (bandValid : ∀ b ∈ bands, b.lower.valid = true ∧ b.upper.valid = true)
    (empty : ∃ b ∈ bands, ∀ s ∈ slacks, s.toRat ≤ b.lower.toRat ∨ b.upper.toRat < s.toRat) :
    ∃ band, firstEmptyBand (slacks, bands) = some band := by
  cases h : firstEmptyBand (slacks, bands) with
  | some band => exact ⟨band, rfl⟩
  | none =>
    obtain ⟨w, present, separated⟩ := empty
    have valid := bandValid w present
    have trueClear := (clear_iff w slacks valid.1 valid.2 canonical).mpr separated
    have falseClear := (findBand_ok slacks bands).2 h w present
    rw [trueClear] at falseClear
    cases falseClear

ptime_compile firstEmptyBand

end TFNP.LinearFixpoint
