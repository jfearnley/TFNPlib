import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.BoundedRecovery

/-! # Correctness of line bisection on the OPDC Boolean grid -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer IsSolution)

private def target (x : Instance) (p : Bits) : Bits :=
  flattenBlocks (walk x (whole x) (guesses x p)).targets

private theorem target_width {x : Instance} {p : Bits} (valid : x.valid = true)
    (width : p.length = (inputAxes x).length) : (target x p).length = p.length := by
  have targets := walk_targets valid (whole x) (guesses x p) (guesses_width width)
  rw [target, flattenBlocks_length targets.2, targets.1, guesses_length, width, inputAxes_length]

private theorem directions_align {x : Instance} {p : Bits} (valid : x.valid = true) (width : p.length = (inputAxes x).length)
    (axis : Nat) : OPDC.directionAt (directionBits (x, p)) axis =
      towardDirection (p[axis]?.getD false) ((target x p)[axis]?.getD false) := by
  simp only [directionBits, valid, ↓reduceIte]
  exact directionAt_toward_zip (target_width valid width).symm axis

private theorem prefix_agrees {x : Instance} {p : Bits} (valid : x.valid = true) (width : p.length = (inputAxes x).length)
    {cut : Nat} (fixed : OPDC.fixedPrefix (directionBits (x, p)) cut = true) : p.take cut = (target x p).take cut := by
  simp only [directionBits, valid, ↓reduceIte] at fixed
  exact fixedPrefix_toward_zip (target_width valid width).symm cut fixed

theorem cubeSameSuffix {x : Instance} {c : BooleanCircuit} {p q : Bits} {cut : Nat}
    (pWidth : p.length = (inputAxes x).length) (qWidth : q.length = (inputAxes x).length)
    (same : (OPDC.coordinates (attachCube (x, c)) p).drop cut = (OPDC.coordinates (attachCube (x, c)) q).drop cut) :
    p.drop cut = q.drop cut := by
  rw [cubeCoordinates x c pWidth, cubeCoordinates x c qWidth, ← List.map_drop, ← List.map_drop] at same
  exact (List.map_injective_iff.mpr (fun a b eq => by cases a <;> cases b <;> simp_all [bitCoordinate])) same

private theorem direction_beq (p q : OPDC.Direction) : (p == q) = true ↔ p = q := by
  cases p <;> cases q <;> decide

private theorem stepUp {p q : Bool} (up : towardDirection p q = .up) : p = false ∧ q = true := by
  cases p <;> cases q <;> simp_all [towardDirection]

private theorem stepDown {p q : Bool} (down : towardDirection p q = .down) : p = true ∧ q = false := by
  cases p <;> cases q <;> simp_all [towardDirection]

private theorem recoverPair_correct {x : Instance} {p q : Bits} {axis : Option Nat} (valid : x.valid = true)
    (quiet : (walk x (whole x) (guesses x p)).broken = none → (walk x (whole x) (guesses x q)).broken = none →
      IsSolution x (match axis with
        | none => duplicateBlocks x (whole x) (guesses x p) (guesses x q)
        | some i => opposingBlocks x (whole x) i (guesses x p) (guesses x q))) :
    IsSolution x (recoverPair x p q axis) := by
  cases first : (walk x (whole x) (guesses x p)).broken with
  | some a =>
    have fits : (whole x).Fits x (guesses x p).length := by rw [guesses_length]; exact whole_fits valid
    simpa only [recoverPair, first] using walk_broken valid fits first
  | none =>
    cases second : (walk x (whole x) (guesses x q)).broken with
    | some a =>
      have fits : (whole x).Fits x (guesses x q).length := by rw [guesses_length]; exact whole_fits valid
      simpa only [recoverPair, first, second] using walk_broken valid fits second
    | none => cases axis <;> simpa only [recoverPair, first, second] using quiet first second

theorem recover_correct (x : Instance) (c : BooleanCircuit)
    (cubeValid : (attachCube (x, c)).valid = true) (inputWidth : c.inputWidth = (inputAxes x).length)
    (evaluate : ∀ p, p.length = (inputAxes x).length → c.eval p = directionBits (x, p))
    (answer : OPDC.Answer) (solution : OPDC.IsSolution (attachCube (x, c)) answer) :
    IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · let cube := attachCube (x, c)
    have width {p : Bits} (good : OPDC.pointCheck cube p = true) : p.length = (inputAxes x).length :=
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1).trans inputWidth
    cases answer with
    | invalidInstance => simp [OPDC.IsSolution, OPDC.check, cubeValid] at solution
    | fixedPoint p =>
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true] at solution
      have pWidth := width solution.1
      have point := prefix_agrees valid pWidth (evaluate p pWidth ▸ solution.2)
      have dims : cube.bounds.length = p.length := by simp [cube, attachCube, cubeBounds, pWidth]
      rw [dims, List.take_length, List.take_of_length_le (target_width valid pWidth).le] at point
      have fixed : (walk x (whole x) (guesses x p)).targets = guesses x p := by
        apply blocks_flatten_injective (walk_targets valid _ _ (guesses_width pWidth)).2 (guesses_width pWidth)
          (walk_targets valid _ _ (guesses_width pWidth)).1
        rw [show flattenBlocks (guesses x p) = p from guesses_reconstruct pWidth]
        exact point.symm
      simpa only [recover, valid, ↓reduceIte] using whole_fixedPoint valid (guesses_length x p) fixed
    | duplicate slice p q =>
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at solution
      obtain ⟨⟨⟨⟨⟨⟨_, pGood⟩, qGood⟩, distinct⟩, same⟩, pFixed⟩, qFixed⟩ := solution
      have pWidth := width pGood
      have qWidth := width qGood
      have pBits : flattenBlocks (guesses x p) = p := guesses_reconstruct pWidth
      have qBits : flattenBlocks (guesses x q) = q := guesses_reconstruct qWidth
      have fits : (whole x).Fits x (guesses x p).length := by rw [guesses_length]; exact whole_fits valid
      simp only [recover, valid, ↓reduceIte]
      apply recoverPair_correct valid
      intro pQuiet qQuiet
      apply duplicateBlocks_correct (cut := slice.length) valid fits ((guesses_length x p).trans (guesses_length x q).symm)
        (guesses_width pWidth) (guesses_width qWidth) pQuiet qQuiet
      · rwa [pBits, qBits]
      · rw [pBits, qBits]; exact cubeSameSuffix pWidth qWidth same
      · rw [pBits]; exact prefix_agrees valid pWidth (evaluate p pWidth ▸ pFixed)
      · rw [qBits]; exact prefix_agrees valid qWidth (evaluate q qWidth ▸ qFixed)
    | opposing slice p q =>
      let i := slice.length - 1
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true, beq_iff_eq, direction_beq] at solution
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨sliceOK, pGood⟩, qGood⟩, same⟩, _⟩, pFixed⟩, qFixed⟩, up⟩, down⟩ := solution
      have pWidth := width pGood
      have qWidth := width qGood
      have pBits : flattenBlocks (guesses x p) = p := guesses_reconstruct pWidth
      have qBits : flattenBlocks (guesses x q) = q := guesses_reconstruct qWidth
      have fits : (whole x).Fits x (guesses x p).length := by rw [guesses_length]; exact whole_fits valid
      have positive : 0 < slice.length := (decide_eq_true_eq.mp (Bool.and_eq_true_iff.mp sliceOK).1)
      have cut : i + 1 = slice.length := Nat.sub_add_cancel positive
      change OPDC.directionAt (c.eval p) i = .up at up
      change OPDC.directionAt (c.eval q) i = .down at down
      rw [evaluate p pWidth, directions_align valid pWidth] at up
      rw [evaluate q qWidth, directions_align valid qWidth] at down
      simp only [recover, valid, ↓reduceIte]
      apply recoverPair_correct valid
      intro pQuiet qQuiet
      apply opposingBlocks_correct (axis := i) valid fits ((guesses_length x p).trans (guesses_length x q).symm)
        (guesses_width pWidth) (guesses_width qWidth) pQuiet qQuiet
      · rw [pBits, qBits, cut]; exact cubeSameSuffix pWidth qWidth same
      · rw [pBits]; exact prefix_agrees valid pWidth (evaluate p pWidth ▸ pFixed)
      · rw [qBits]; exact prefix_agrees valid qWidth (evaluate q qWidth ▸ qFixed)
      · change (target x p)[i]?.getD false ≠ (target x q)[i]?.getD false
        rw [(stepUp up).2, (stepDown down).2]
        decide
    | outward slice p =>
      let i := slice.length - 1
      simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        direction_beq] at solution
      obtain ⟨⟨⟨sliceOK, pGood⟩, _⟩, direction⟩ := solution
      have pWidth := width pGood
      have ⟨positive, bounded⟩ := Bool.and_eq_true_iff.mp sliceOK
      have axisFits : i < cube.bounds.length := by
        have pos : 0 < slice.length := of_decide_eq_true positive
        have bound : slice.length ≤ cube.bounds.length := of_decide_eq_true bounded
        unfold i
        omega
      have index : i < p.length := by simpa [cube, attachCube, cubeBounds, pWidth] using axisFits
      have edge : cube.bounds[i]?.getD 0 = 1 := by
        rw [List.getElem?_eq_getElem axisFits]
        simp [cube, attachCube, cubeBounds]
      have eval : (attachCube (x, c)).directions.eval p = directionBits (x, p) := evaluate p pWidth
      have edge' : (attachCube (x, c)).bounds[slice.length - 1]?.getD 0 = 1 := edge
      rw [cubeCoordinates x c pWidth, List.getElem?_map, List.getElem?_eq_getElem index, Option.map_some, Option.getD_some,
        eval, directions_align valid pWidth, edge'] at direction
      rcases direction with ⟨coordinate, down⟩ | ⟨coordinate, up⟩
      · have current := (stepDown down).1
        change p[i]?.getD false = true at current
        simp only [List.getElem?_eq_getElem index, Option.getD_some] at current
        simp [bitCoordinate, current] at coordinate
      · have current := (stepUp up).1
        change p[i]?.getD false = false at current
        simp only [List.getElem?_eq_getElem index, Option.getD_some] at current
        simp [bitCoordinate, current] at coordinate
  · simp [recover, valid, IsSolution, PaddedUniqueForwardEOPL.check]

theorem recoverBounded_correct (x : Instance) (c : BooleanCircuit)
    (cubeValid : (attachCube (x, c)).valid = true) (inputWidth : c.inputWidth = (inputAxes x).length)
    (evaluate : ∀ p, p.length = (inputAxes x).length → c.eval p = directionBits (x, p))
    (answer : OPDC.Answer) (solution : OPDC.IsSolution (attachCube (x, c)) answer) :
    IsSolution x (recoverBounded (x, answer)) := by
  have same : recoverBounded (x, answer) = recover (x, answer) := by
    by_cases valid : x.valid = true
    · let cube := attachCube (x, c)
      have width {p : Bits} (good : OPDC.pointCheck cube p = true) : p.length = (inputAxes x).length :=
        (beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).1).trans inputWidth
      cases answer with
      | fixedPoint p => exact recoverBounded_fixedPoint_eq valid p
      | invalidInstance | outward => simp [recoverBounded, recover, valid]
      | duplicate _ p q =>
        simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true] at solution
        obtain ⟨⟨⟨⟨⟨⟨_, pGood⟩, qGood⟩, _⟩, _⟩, _⟩, _⟩ := solution
        simpa only [recoverBounded, recover, valid, ↓reduceIte] using
          recoverBoundedPair_eq (axis := none) valid (width pGood) (width qGood) (by simp)
      | opposing slice p q =>
        simp only [OPDC.IsSolution, OPDC.check, cubeValid, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at solution
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨sliceOK, pGood⟩, qGood⟩, shared⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := solution
        have positive : 0 < slice.length := of_decide_eq_true (Bool.and_eq_true_iff.mp sliceOK).1
        have suffix := cubeSameSuffix (width pGood) (width qGood) shared
        have align (i : Nat) (eq : some (slice.length - 1) = some i) : p.drop (i + 1) = q.drop (i + 1) := by
          rw [← Option.some.inj eq, Nat.sub_add_cancel positive]
          exact suffix
        simpa only [recoverBounded, recover, valid, ↓reduceIte] using
          recoverBoundedPair_eq valid (width pGood) (width qGood) align
    · simp [recoverBounded, recover, valid]
  rw [same]
  exact recover_correct x c cubeValid inputWidth evaluate answer solution

end TFNP.PaddedLineBisection
