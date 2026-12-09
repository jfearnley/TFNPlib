import TFNP.Reductions.LinearFixpointToEndOfLine.SlackGap

/-!
# Computing the slack bands

Walk through the dyadic thresholds by dividing their denominators by the
fixed amplification factor. The largest denominator is supplied once.
-/

namespace TFNP.LinearFixpoint

private def makeBand (factor denominator : Nat) : SlackBand :=
  ⟨⟨1, denominator⟩, ⟨1, denominator / factor⟩⟩

private def makeBands (factor : Nat) : List Unit → Nat → List SlackBand
  | [], d => [makeBand factor d]
  | _ :: rest, d => makeBand factor d :: makeBands factor rest (d / factor)

def generateBands (input : Nat × Nat × List Unit) : List SlackBand :=
  makeBands input.1 input.2.2 input.2.1

private theorem makeBands_length (factor : Nat) (rows : List Unit) (d : Nat) :
    (makeBands factor rows d).length = rows.length + 1 := by
  induction rows generalizing d with
  | nil => rfl
  | cons tick rest ih => simp only [makeBands, List.length_cons, ih]

@[simp] theorem generateBands_length (factor denominator : Nat) (rows : List Unit) :
    (generateBands (factor, denominator, rows)).length = rows.length + 1 :=
  makeBands_length factor rows denominator

theorem generateBands_at (factor base : Nat) (rows : List Unit) (positive : 0 < factor)
    (k : Fin (rows.length + 1)) :
    let bands := generateBands (factor, base * factor^(rows.length+1), rows)
    bands[k.val]'((generateBands_length factor _ rows).symm ▸ k.isLt) =
      ⟨⟨1, base * factor^(rows.length+1-k.val)⟩, ⟨1, base * factor^(rows.length-k.val)⟩⟩ := by
  induction rows with
  | nil =>
    have zero : k.val = 0 := by have lt := k.isLt; simp only [List.length_nil] at lt; omega
    change [makeBand factor (base * factor^1)][k.val] = _
    simp only [zero, Nat.sub_zero, List.length_nil, makeBand, pow_one, pow_zero,
      Nat.mul_one, Nat.mul_div_cancel _ positive]
    simp only [Nat.zero_add, pow_one]
    rfl
  | cons tick rest ih =>
    have div : base * factor^(rest.length+1+1) / factor = base * factor^(rest.length+1) := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_div_cancel _ positive]
    refine Fin.cases ?_ (fun j => ?_) k
    · change (makeBand factor (base * factor^(rest.length+1+1)) ::
          makeBands factor rest (base * factor^(rest.length+1+1) / factor))[0] = _
      simp only [List.getElem_cons_zero, makeBand, div, List.length_cons, Fin.val_zero, Nat.sub_zero]
    · have inside : j.val + 1 < (makeBand factor (base * factor^(rest.length+1+1)) ::
          makeBands factor rest (base * factor^(rest.length+1+1) / factor)).length := by
        simp only [List.length_cons, makeBands_length]
        exact Nat.add_lt_add_right j.isLt 1
      change (makeBand factor (base * factor^(rest.length+1+1)) ::
          makeBands factor rest (base * factor^(rest.length+1+1) / factor))[j.val+1]'inside = _
      simp only [List.getElem_cons_succ, div, List.length_cons, Fin.val_succ, Nat.add_sub_add_right]
      exact ih j

private theorem fraction_valid (d : Nat) (positive : 0 < d) : (⟨1,d⟩ : Rational).valid = true := by
  rw [Rational.valid_iff]
  exact ⟨positive, Nat.gcd_one_left _⟩

private theorem fraction_toRat (d : Nat) : (⟨1,d⟩ : Rational).toRat = 1 / (d : Rat) := by
  simp [Rational.toRat, Rat.mkRat_eq_divInt, Rat.divInt_eq_div]

/-- Each generated band is valid and its thresholds are consecutive
multiples of the starting tolerance. -/
theorem generateBands_values (factor base : Nat) (rows : List Unit) (factorPos : 0 < factor)
    (basePos : 0 < base) (k : Fin (rows.length+1)) :
    let bands := generateBands (factor, base * factor^(rows.length+1), rows)
    let band := bands[k.val]'((generateBands_length factor _ rows).symm ▸ k.isLt)
    let tol := (1 : Rat) / ((base : Rat) * (factor : Rat)^(rows.length+1))
    band.lower.valid = true ∧ band.upper.valid = true ∧
      band.lower.toRat = tol * (factor : Rat)^k.val ∧ band.upper.toRat = tol * (factor : Rat)^(k.val+1) := by
  dsimp only
  rw [generateBands_at factor base rows factorPos k]
  have fb : (factor : Rat) ≠ 0 := by exact_mod_cast factorPos.ne'
  have powers (a b : Nat) (h : a + b = rows.length + 1) :
      (1 : Rat) / ((base : Rat) * (factor : Rat)^a) =
        1 / ((base : Rat) * (factor : Rat)^(rows.length+1)) * (factor : Rat)^b := by
    rw [← h, pow_add, ← mul_assoc]
    symm
    calc
      _ = ((1 : Rat) / ((base : Rat) * (factor : Rat)^a) / (factor : Rat)^b) * (factor : Rat)^b := by
        rw [div_div]
      _ = _ := div_mul_cancel₀ _ (pow_ne_zero _ fb)
  refine ⟨fraction_valid _ (Nat.mul_pos basePos (Nat.pow_pos factorPos)),
    fraction_valid _ (Nat.mul_pos basePos (Nat.pow_pos factorPos)), ?_, ?_⟩
  · rw [fraction_toRat, Nat.cast_mul, Nat.cast_pow]
    exact powers _ _ (by have lt := k.isLt; omega)
  · rw [fraction_toRat, Nat.cast_mul, Nat.cast_pow]
    exact powers _ _ (by have lt := k.isLt; omega)

/-- Searching the generated bands succeeds and returns a band with the
claimed thresholds and no slack in its interior. -/
theorem generatedBand_found (factor base : Nat) (rows : List Unit) (slacks : List Rational)
    (sameLength : rows.length = slacks.length) (grows : 1 < factor) (basePos : 0 < base)
    (valid : ∀ s ∈ slacks, s.valid = true) :
    let bands := generateBands (factor, base * factor^(rows.length+1), rows)
    let tol := (1 : Rat) / ((base : Rat) * (factor : Rat)^(rows.length+1))
    ∃ band, firstEmptyBand (slacks, bands) = some band ∧
      (∃ k ≤ rows.length, band.lower.toRat = tol * (factor : Rat)^k ∧
        band.upper.toRat = tol * (factor : Rat)^(k+1)) ∧
      ∀ s ∈ slacks, s.toRat ≤ band.lower.toRat ∨ band.upper.toRat < s.toRat := by
  let bands := generateBands (factor, base * factor^(rows.length+1), rows)
  let tol := (1 : Rat) / ((base : Rat) * (factor : Rat)^(rows.length+1))
  have factorPos : 0 < factor := (Nat.zero_lt_succ 0).trans grows
  have positive : 0 < tol := by
    apply div_pos one_pos (mul_pos _ (pow_pos _ _))
    · exact_mod_cast basePos
    · exact_mod_cast factorPos
  have rationalGrows : (1 : Rat) < factor := by exact_mod_cast grows
  have width : bands.length = rows.length + 1 := generateBands_length ..
  have bandValid (band : SlackBand) (present : band ∈ bands) :
      band.lower.valid = true ∧ band.upper.valid = true := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp present
    have values := generateBands_values factor base rows factorPos basePos ⟨k, width ▸ hk⟩
    exact ⟨values.1, values.2.1⟩
  obtain ⟨k, bound, empty⟩ := exists_slack_gap (slacks.map Rational.toRat) tol factor positive rationalGrows
  have inside : k ≤ rows.length := by simpa only [List.length_map, sameLength] using bound
  have kLt : k < bands.length := width.symm ▸ Nat.lt_succ_of_le inside
  have facts := generateBands_values factor base rows factorPos basePos ⟨k, Nat.lt_succ_of_le inside⟩
  have someEmpty : ∃ b ∈ bands, ∀ s ∈ slacks, s.toRat ≤ b.lower.toRat ∨ b.upper.toRat < s.toRat := by
    refine ⟨bands[k], List.getElem_mem kLt, fun s hs => ?_⟩
    have lower : bands[k].lower.toRat = tol * (factor : Rat)^k := facts.2.2.1
    have upper : bands[k].upper.toRat = tol * (factor : Rat)^(k+1) := facts.2.2.2
    rw [lower, upper]
    exact empty _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  obtain ⟨band, found⟩ := firstEmptyBand_exists slacks bands valid bandValid someEmpty
  obtain ⟨present, separates⟩ := firstEmptyBand_sound slacks bands valid bandValid found
  obtain ⟨j, hj, same⟩ := List.mem_iff_getElem.mp present
  have jLt : j < rows.length + 1 := width ▸ hj
  have values := generateBands_values factor base rows factorPos basePos ⟨j, jLt⟩
  refine ⟨band, found, ⟨j, Nat.le_of_lt_succ jLt, ?_, ?_⟩, separates⟩
  · rw [← same]
    exact values.2.2.1
  · rw [← same]
    exact values.2.2.2

ptime_compile generateBands
end TFNP.LinearFixpoint
