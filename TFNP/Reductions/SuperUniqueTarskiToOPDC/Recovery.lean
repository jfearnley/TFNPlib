import TFNP.Reductions.SuperUniqueTarskiToOPDC.Directions
import TFNP.Reductions.OPDCToUniqueForwardEOPL.PointWires

/-! # Recovering fixed points and violations from OPDC answers -/

namespace TFNP.SuperUniqueTarskiToOPDC

open PTime.Encoding SuperUniqueTarski

private def prefixMask (x : Instance) (k : Nat) : Bits :=
  (List.range x.bounds.length).map fun i => decide (i < k)

private def projectImage (x : Instance) (k : Nat) (p image : Bits) : Bits :=
  let cut := k * x.grid.slotWidth
  image.take cut ++ p.drop cut

def recover : Instance × OPDC.Answer → Answer
  | (_, .invalidInstance) => .invalidInstance
  | (_, .fixedPoint p) => .fixedPoint p
  | (x, .duplicate slice p q) =>
      let free := prefixMask x slice.length
      if below x p q then .nonunique free q p else .nonunique free p q
  | (x, .opposing slice p q) =>
      let fp := x.circuit.eval p
      let fq := x.circuit.eval q
      if !pointCheck x fp then .outsideGrid p
      else if !pointCheck x fq then .outsideGrid q
      else
        let p' := projectImage x slice.length p fp
        let q' := projectImage x slice.length q fq
        if !below x fp (x.circuit.eval p') then .nonmonotone p p'
        else if !below x (x.circuit.eval q') fq then .nonmonotone q' q
        else .nonunique (prefixMask x slice.length) p' q'
  | (_, .outward _ p) => .outsideGrid p

private theorem coordinate_get (x : Instance) (p : Bits) {i : Nat} (hi : i < x.bounds.length) :
    (OPDC.coordinates x.grid p)[i]'(by simpa [Instance.grid] using hi) = coordinate x p i := by
  simp [OPDC.coordinates, coordinate, Instance.grid]

private theorem coordinate_getD (x : Instance) (p : Bits) {i : Nat} (hi : i < x.bounds.length) :
    (OPDC.coordinates x.grid p)[i]?.getD 0 = coordinate x p i := by
  rw [List.getElem?_eq_getElem (by simpa [Instance.grid] using hi), Option.getD_some,
    coordinate_get x p hi]

private theorem check_point (x : Instance) (p : Bits) :
    pointCheck x p = true ↔ p.length = x.circuit.inputWidth ∧
      ∀ i, (hi : i < x.bounds.length) → coordinate x p i ≤ x.bounds[i] := by
  rw [pointCheck, OPDC.pointCheck_iff, OPDC.InGrid, List.forall₂_iff_get]
  simp only [List.get_eq_getElem]
  constructor
  · rintro ⟨length, _, bounded⟩
    exact ⟨length, fun i hi => by
      rw [← coordinate_get x p hi]
      exact bounded i (by simpa [Instance.grid] using hi) hi⟩
  · rintro ⟨length, bounded⟩
    refine ⟨length, by simp [Instance.grid], ?_⟩
    intro i _ hi
    rw [coordinate_get x p hi]
    exact bounded i hi

private theorem point_ext (x : Instance) (valid : x.valid = true) (p q : Bits)
    (lp : p.length = x.circuit.inputWidth) (lq : q.length = x.circuit.inputWidth)
    (same : ∀ i < x.bounds.length, coordinate x p i = coordinate x q i) : p = q := by
  have width := (valid_spec valid).2.2
  have restore (v : Bits) (len : v.length = x.circuit.inputWidth) :
      OPDC.encodePoint x.grid (OPDC.coordinates x.grid v) = v := by
    change GridCoordinates.encode (GridCoordinates.slotTicks x.bounds)
      (GridCoordinates.decode x.grid.slotWidth x.bounds.length v) = v
    have ticks : (GridCoordinates.slotTicks x.bounds).length = x.grid.slotWidth :=
      GridCoordinates.slotTicks_length x.bounds
    rw [← ticks]
    exact GridCoordinates.encode_decode _ _ _ (by rw [len, width, ticks])
  have eq : OPDC.coordinates x.grid p = OPDC.coordinates x.grid q := by
    apply List.ext_getElem (by simp)
    intro i hi _
    have h : i < x.bounds.length := by simpa [Instance.grid] using hi
    rw [coordinate_get x p h, coordinate_get x q h]
    exact same i h
  rw [← restore p lp, ← restore q lq, eq]

private theorem pointCheck_build (x : Instance) (valid : x.valid = true) (p : Bits) :
    OPDC.pointCheck (build x) p = pointCheck x p := by
  have input := OPDC.pointWidth (by rw [build_valid, valid] : (build x).valid = true)
  have width := (valid_spec valid).2.2
  simp only [build, valid, ite_true, OPDC.Instance.slotWidth] at input
  rw [pointCheck]
  unfold OPDC.pointCheck
  rw [show (build x).directions.inputWidth = x.grid.directions.inputWidth by
    simpa [build, valid, Instance.grid, OPDC.Instance.slotWidth] using input.trans width.symm]
  simp [build, valid, Instance.grid, OPDC.coordinates, OPDC.Instance.slotWidth]

private theorem coord_build (x : Instance) (valid : x.valid = true) (p : Bits) :
    OPDC.coordinates (build x) p = OPDC.coordinates x.grid p := by
  simp [build, valid, Instance.grid, OPDC.coordinates, OPDC.Instance.slotWidth]

private theorem below_iff (x : Instance) (p q : Bits) :
    below x p q = true ↔ ∀ i < x.bounds.length, coordinate x p i ≤ coordinate x q i := by
  simp [below, List.all_eq_true]

private theorem mask_get (x : Instance) (k : Nat) {i : Nat} (hi : i < x.bounds.length) :
    (prefixMask x k)[i]?.getD false = decide (i < k) := by
  rw [List.getElem?_eq_getElem (by simpa [prefixMask] using hi), Option.getD_some]
  simp [prefixMask]

private theorem belowOn_prefix (x : Instance) (p q : Bits) (k : Nat) :
    belowOn x (prefixMask x k) p q = true ↔
      ∀ i < x.bounds.length, i < k → coordinate x p i ≤ coordinate x q i := by
  simp only [belowOn, List.all_eq_true, List.mem_range]
  constructor <;> intro h i hi
  · intro free
    simpa [mask_get x k hi, free] using h i hi
  · by_cases free : i < k
    · simpa [mask_get x k hi, free] using h i hi free
    · simp [mask_get x k hi, free]

private theorem sameSlice_prefix (x : Instance) (p q : Bits) (k : Nat) :
    sameSlice x (prefixMask x k) p q = true ↔
      ∀ i < x.bounds.length, k ≤ i → coordinate x p i = coordinate x q i := by
  simp only [sameSlice, List.all_eq_true, List.mem_range]
  constructor <;> intro h i hi
  · intro fixed
    simpa [mask_get x k hi, Nat.not_lt_of_ge fixed] using h i hi
  · by_cases fixed : k ≤ i
    · simpa [mask_get x k hi, Nat.not_lt_of_ge fixed] using h i hi fixed
    · simp [mask_get x k hi, Nat.lt_of_not_ge fixed]

private theorem suffix_agrees (x : Instance) (p q : Bits) (k : Nat)
    (same : (OPDC.coordinates x.grid p).drop k = (OPDC.coordinates x.grid q).drop k)
    (i : Nat) (hi : i < x.bounds.length) (hk : k ≤ i) :
    coordinate x p i = coordinate x q i := by
  have atIndex := congrArg (fun l : List Nat => l[i - k]?) same
  simp only [List.getElem?_drop, Nat.add_sub_of_le hk] at atIndex
  simpa only [coordinate_getD x p hi, coordinate_getD x q hi] using
    congrArg (·.getD 0) atIndex

private theorem project_length (x : Instance) (k : Nat) (p image : Bits)
    (same : image.length = p.length) :
    (projectImage x k p image).length = p.length := by
  simp only [projectImage, List.length_append, List.length_take, List.length_drop, same]
  omega

private theorem project_coordinate (x : Instance) (k : Nat) (p image : Bits)
    (len : image.length = x.bounds.length * x.grid.slotWidth) (hk : k ≤ x.bounds.length)
    (i : Nat) : coordinate x (projectImage x k p image) i =
      if i < k then coordinate x image i else coordinate x p i := by
  let w := x.grid.slotWidth
  let b := k * w
  let a := i * w
  have cut : b ≤ image.length := by
    rw [len]
    exact Nat.mul_le_mul_right _ hk
  have takeLen : (image.take b).length = b := by simp [Nat.min_eq_left cut]
  change LocalOpt.unsigned ((((image.take b) ++ p.drop b).drop a).take w) =
    if i < k then LocalOpt.unsigned ((image.drop a).take w)
    else LocalOpt.unsigned ((p.drop a).take w)
  by_cases before : i < k
  · have within : a + w ≤ b := by
      simpa [a, b, Nat.succ_mul] using Nat.mul_le_mul_right w (Nat.succ_le_of_lt before)
    rw [ite_eq_left before, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop, takeLen]; omega),
      List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  · have after : b ≤ a := Nat.mul_le_mul_right _ (Nat.le_of_not_gt before)
    have empty : (image.take b).drop a = [] := List.drop_eq_nil_iff.mpr (takeLen.symm ▸ after)
    rw [ite_eq_right before, List.drop_append, empty, List.nil_append, takeLen,
      List.drop_drop, Nat.add_sub_of_le after]

private theorem project_in_grid (x : Instance) (valid : x.valid = true) (k : Nat)
    (hk : k ≤ x.bounds.length) (p image : Bits)
    (hp : pointCheck x p = true) (hf : pointCheck x image = true) :
    pointCheck x (projectImage x k p image) = true := by
  obtain ⟨lp, bp⟩ := (check_point x p).mp hp
  obtain ⟨lf, bf⟩ := (check_point x image).mp hf
  refine (check_point _ _).mpr ⟨(project_length _ _ _ _ (lf.trans lp.symm)).trans lp, ?_⟩
  intro i hi
  rw [project_coordinate x k p image (lf.trans (valid_spec valid).2.2) hk]
  split
  · exact bf i hi
  · exact bp i hi

private theorem direction_comparisons (x : Instance) (valid : x.valid = true) (p : Bits)
    (hp : pointCheck x p = true) (i : Nat) (hi : i < x.bounds.length) :
    let d := OPDC.directionAt ((build x).directions.eval p) i
    (d = .stay ↔ coordinate x (x.circuit.eval p) i = coordinate x p i) ∧
    (d = .up ↔ coordinate x p i < coordinate x (x.circuit.eval p) i) ∧
    (d = .down ↔ coordinate x (x.circuit.eval p) i < coordinate x p i) := by
  dsimp only
  rw [directionAt_build x valid p ((check_point x p).mp hp).1 i hi]
  generalize coordinate x (x.circuit.eval p) i = target
  generalize coordinate x p i = source
  split
  · rename_i h
    simp [Nat.ne_of_lt h, Nat.not_lt_of_ge (Nat.le_of_lt h), h]
  · split
    · rename_i h
      simp [Nat.ne_of_gt h, Nat.not_lt_of_ge (Nat.le_of_lt h), h]
    · have equal : target = source := by omega
      simp [equal]

private theorem direction_beq (p q : OPDC.Direction) : (p == q) = true ↔ p = q := by
  cases p <;> cases q <;> decide

private theorem prefix_fixed (x : Instance) (valid : x.valid = true) (p : Bits)
    (hp : pointCheck x p = true) (k : Nat)
    (fixed : OPDC.fixedPrefix ((build x).directions.eval p) k = true) :
    ∀ i < x.bounds.length, i < k → coordinate x (x.circuit.eval p) i = coordinate x p i := by
  simp only [OPDC.fixedPrefix, List.all_eq_true, List.mem_range, direction_beq] at fixed
  exact fun i hi hk => (direction_comparisons x valid p hp i hi).1.mp (fixed i hk)

private theorem nonunique_of_prefix (x : Instance) (k : Nat) (p q : Bits)
    (valid : x.valid = true) (hp : pointCheck x p = true) (hq : pointCheck x q = true)
    (suffix : ∀ i < x.bounds.length, k ≤ i → coordinate x p i = coordinate x q i)
    (separated : ¬ ∀ i < x.bounds.length, coordinate x p i ≤ coordinate x q i)
    (up : ∀ i < x.bounds.length, i < k → coordinate x p i ≤ coordinate x (x.circuit.eval p) i)
    (down : ∀ i < x.bounds.length, i < k → coordinate x (x.circuit.eval q) i ≤ coordinate x q i) :
    IsSolution x (.nonunique (prefixMask x k) p q) := by
  have notBelow : below x p q = false := Bool.eq_false_iff.mpr fun h => separated ((below_iff _ _ _).mp h)
  have length : (prefixMask x k).length = x.bounds.length := by simp [prefixMask]
  have same := (sameSlice_prefix x p q k).mpr suffix
  have upCheck := (belowOn_prefix x p (x.circuit.eval p) k).mpr up
  have downCheck := (belowOn_prefix x (x.circuit.eval q) q k).mpr down
  simp only [IsSolution, check, valid, length, hp, hq, same, notBelow, upCheck, downCheck,
    beq_self_eq_true, Bool.not_false, Bool.and_self]

private theorem outside_of (x : Instance) (p : Bits)
    (valid : x.valid = true) (hp : pointCheck x p = true)
    (bad : pointCheck x (x.circuit.eval p) = false) : IsSolution x (.outsideGrid p) := by
  simp only [IsSolution, check, valid, hp, bad, Bool.not_false, Bool.and_self]

private theorem nonmonotone_of (x : Instance) (p q : Bits) (valid : x.valid = true)
    (hp : pointCheck x p = true) (hq : pointCheck x q = true)
    (le : below x p q = true) (bad : below x (x.circuit.eval p) (x.circuit.eval q) = false) :
    IsSolution x (.nonmonotone p q) := by
  simp only [IsSolution, check, valid, hp, hq, le, bad, Bool.not_false, Bool.and_self]

private theorem recover_duplicate (x : Instance) (slice : List Unit) (p q : Bits)
    (valid : x.valid = true) (hp : pointCheck x p = true) (hq : pointCheck x q = true)
    (neq : p ≠ q)
    (same : (OPDC.coordinates x.grid p).drop slice.length = (OPDC.coordinates x.grid q).drop slice.length)
    (fp : OPDC.fixedPrefix ((build x).directions.eval p) slice.length = true)
    (fq : OPDC.fixedPrefix ((build x).directions.eval q) slice.length = true) :
    IsSolution x (recover (x, .duplicate slice p q)) := by
  have fixedP := prefix_fixed x valid p hp _ fp
  have fixedQ := prefix_fixed x valid q hq _ fq
  have suffix := suffix_agrees x p q _ same
  simp only [recover]
  split
  · rename_i pq
    apply nonunique_of_prefix x _ q p valid hq hp
      (fun i hi hk => (suffix i hi hk).symm) ?_
      (fun i hi hk => (fixedQ i hi hk).ge) (fun i hi hk => (fixedP i hi hk).le)
    intro qp
    apply neq
    apply point_ext x valid p q ((check_point _ _).mp hp).1 ((check_point _ _).mp hq).1
    exact fun i hi => Nat.le_antisymm ((below_iff _ _ _).mp pq i hi) (qp i hi)
  · rename_i notPQ
    exact nonunique_of_prefix x _ p q valid hp hq suffix
      (fun pq => notPQ ((below_iff _ _ _).mpr pq))
      (fun i hi hk => (fixedP i hi hk).ge) (fun i hi hk => (fixedQ i hi hk).le)

private theorem recover_opposing (x : Instance) (slice : List Unit) (p q : Bits)
    (valid : x.valid = true) (hp : pointCheck x p = true) (hq : pointCheck x q = true)
    (hk : 0 < slice.length) (kn : slice.length ≤ x.bounds.length)
    (same : (OPDC.coordinates x.grid p).drop slice.length = (OPDC.coordinates x.grid q).drop slice.length)
    (adjacent : coordinate x q (slice.length - 1) = coordinate x p (slice.length - 1) + 1)
    (fixedP : OPDC.fixedPrefix ((build x).directions.eval p) (slice.length - 1) = true)
    (fixedQ : OPDC.fixedPrefix ((build x).directions.eval q) (slice.length - 1) = true)
    (upward : OPDC.directionAt ((build x).directions.eval p) (slice.length - 1) = .up)
    (downward : OPDC.directionAt ((build x).directions.eval q) (slice.length - 1) = .down) :
    IsSolution x (recover (x, .opposing slice p q)) := by
  let k := slice.length
  let i := k - 1
  have hi : i < x.bounds.length := by dsimp [i, k]; omega
  let fp := x.circuit.eval p
  let fq := x.circuit.eval q
  have up : coordinate x p i < coordinate x fp i :=
    (direction_comparisons x valid p hp i hi).2.1.mp upward
  have down : coordinate x fq i < coordinate x q i :=
    (direction_comparisons x valid q hq i hi).2.2.mp downward
  have limit := (valid_spec valid).2.2
  let p' := projectImage x k p fp
  let q' := projectImage x k q fq
  change IsSolution x (if !pointCheck x fp then .outsideGrid p
    else if !pointCheck x fq then .outsideGrid q
    else if !below x fp (x.circuit.eval p') then .nonmonotone p p'
    else if !below x (x.circuit.eval q') fq then .nonmonotone q' q
    else .nonunique (prefixMask x k) p' q')
  cases hfp : pointCheck x fp with
  | false => exact outside_of x p valid hp hfp
  | true =>
    cases hfq : pointCheck x fq with
    | false => exact outside_of x q valid hq hfq
    | true =>
      have wp := ((check_point x fp).mp hfp).1.trans limit
      have wq := ((check_point x fq).mp hfq).1.trans limit
      have pp := project_in_grid x valid k kn p fp hp hfp
      have qq := project_in_grid x valid k kn q fq hq hfq
      have cp := project_coordinate x k p fp wp kn
      have cq := project_coordinate x k q fq wq kn
      have leP : below x p p' = true := (below_iff _ _ _).mpr fun j hj => by
        rw [cp]
        split
        · rename_i free
          by_cases earlier : j < i
          · exact (prefix_fixed x valid p hp i fixedP j hj earlier).ge
          · have eq : j = i := by dsimp [i, k] at *; omega
            simpa [eq] using up.le
        · exact le_rfl
      have leQ : below x q' q = true := (below_iff _ _ _).mpr fun j hj => by
        rw [cq]
        split
        · rename_i free
          by_cases earlier : j < i
          · exact (prefix_fixed x valid q hq i fixedQ j hj earlier).le
          · have eq : j = i := by dsimp [i, k] at *; omega
            simpa [eq] using down.le
        · exact le_rfl
      cases mp : below x fp (x.circuit.eval p') with
      | false => exact nonmonotone_of x p p' valid hp pp leP mp
      | true =>
        cases mq : below x (x.circuit.eval q') fq with
        | false => exact nonmonotone_of x q' q valid qq hq leQ mq
        | true =>
          change IsSolution x (.nonunique (prefixMask x k) p' q')
          apply nonunique_of_prefix x k p' q' valid pp qq
          · intro j hj suffix
            rw [cp, cq, ite_eq_right (Nat.not_lt_of_ge suffix), ite_eq_right (Nat.not_lt_of_ge suffix)]
            exact suffix_agrees x p q k same j hj suffix
          · intro ordered
            have free : i < k := by dsimp [i, k]; omega
            have edge := ordered i hi
            rw [cp, cq, ite_eq_left free, ite_eq_left free] at edge
            change coordinate x q i = coordinate x p i + 1 at adjacent
            omega
          · intro j hj free
            rw [cp, ite_eq_left free]
            exact (below_iff _ _ _).mp mp j hj
          · intro j hj free
            rw [cq, ite_eq_left free]
            exact (below_iff _ _ _).mp mq j hj

theorem correct (x : Instance) (a : OPDC.Answer) :
    OPDC.IsSolution (build x) a → IsSolution x (recover (x, a)) := by
  cases a with
  | invalidInstance =>
    intro accepted
    simpa only [OPDC.IsSolution, OPDC.check, IsSolution, check, recover, build_valid] using accepted
  | fixedPoint p =>
    simp only [OPDC.IsSolution, OPDC.check, Bool.and_eq_true, build_valid]
    rintro ⟨⟨valid, hp⟩, fixed⟩
    rw [pointCheck_build x valid] at hp
    have axes : (build x).bounds.length = x.bounds.length := by simp [build, valid]
    rw [axes] at fixed
    have len := (check_point _ _).mp hp |>.1
    have eq := point_ext x valid (x.circuit.eval p) p
      (by rw [BooleanCircuit.eval_length, (valid_spec valid).2.1]) len
      (fun i hi => prefix_fixed x valid p hp _ fixed i hi hi)
    simp only [IsSolution, recover, check, valid, hp, eq, beq_self_eq_true, Bool.and_self]
  | duplicate slice p q =>
    simp only [OPDC.IsSolution, OPDC.check, Bool.and_eq_true, build_valid, beq_iff_eq,
      bne_iff_ne]
    rintro ⟨⟨⟨⟨⟨⟨⟨valid, _⟩, hp⟩, hq⟩, neq⟩, same⟩, fp⟩, fq⟩
    rw [pointCheck_build x valid] at hp hq
    rw [coord_build x valid, coord_build x valid] at same
    exact recover_duplicate x slice p q valid hp hq neq same fp fq
  | opposing slice p q =>
    simp only [OPDC.IsSolution, OPDC.check, Bool.and_eq_true, build_valid, beq_iff_eq, direction_beq]
    rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨valid, hs⟩, hp⟩, hq⟩, same⟩, adjacent⟩, fp⟩, fq⟩, up⟩, down⟩
    rw [pointCheck_build x valid] at hp hq
    rw [coord_build x valid, coord_build x valid] at same adjacent
    have hk : 0 < slice.length ∧ slice.length ≤ x.bounds.length := by
      simpa [OPDC.sliceCheck, build, valid] using hs
    have hi : slice.length - 1 < x.bounds.length := by omega
    rw [coordinate_getD x p hi, coordinate_getD x q hi] at adjacent
    exact recover_opposing x slice p q valid hp hq hk.1 hk.2 same adjacent fp fq up down
  | outward slice p =>
    simp only [OPDC.IsSolution, OPDC.check, Bool.and_eq_true, Bool.or_eq_true, build_valid, beq_iff_eq, direction_beq]
    rintro ⟨⟨⟨⟨valid, hs⟩, hp⟩, _⟩, edge⟩
    rw [pointCheck_build x valid] at hp
    have hk : 0 < slice.length ∧ slice.length ≤ x.bounds.length := by
      simpa [OPDC.sliceCheck, build, valid] using hs
    let i := slice.length - 1
    have hi : i < x.bounds.length := by dsimp [i]; omega
    rw [coord_build x valid, coordinate_getD x p hi] at edge
    have bounds : (build x).bounds[i]?.getD 0 = x.bounds[i] := by
      simp [build, valid, List.getElem?_eq_getElem hi]
    rw [bounds] at edge
    have dirs := direction_comparisons x valid p hp i hi
    have bad : pointCheck x (x.circuit.eval p) = false := Bool.eq_false_iff.mpr fun good => by
      rcases edge with ⟨atZero, hd⟩ | ⟨atMax, hu⟩
      · have h := dirs.2.2.mp hd
        omega
      · have h := dirs.2.1.mp hu
        have inside := ((check_point _ _).mp good).2 i hi
        omega
    exact outside_of x p valid hp bad

/-- Every OPDC violation recovers a Super-Unique-Tarski violation. -/
theorem recover_violation (x : Instance) (a : OPDC.Answer)
    (violation : ∀ p, a ≠ .fixedPoint p) : ∀ p, recover (x, a) ≠ .fixedPoint p := by
  intro p
  cases a with
  | invalidInstance | outward => simp [recover]
  | fixedPoint q => exact False.elim (violation q rfl)
  | duplicate => simp only [recover]; split <;> simp
  | opposing =>
    simp only [recover]
    split
    · simp
    · split
      · simp
      · split
        · simp
        · split <;> simp

/-- A violation-free source instance gives a violation-free OPDC instance. -/
theorem preserves_promise (x : Instance)
    (promised : ∀ a, (∀ p, a ≠ .fixedPoint p) → ¬ IsSolution x a)
    (a : OPDC.Answer) (violation : ∀ p, a ≠ .fixedPoint p) :
    ¬ OPDC.IsSolution (build x) a :=
  fun accepted => promised _ (recover_violation x a violation) (correct x a accepted)

end TFNP.SuperUniqueTarskiToOPDC
