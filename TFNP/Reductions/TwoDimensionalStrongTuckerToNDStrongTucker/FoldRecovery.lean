import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.SquareEncoding

/-! # Recover a two-dimensional Strong Tucker solution from the folded grid -/

namespace TFNP.StrongTuckerFolding

open PlanarPath

def recoverFolded (input : Tucker.Instance × Tucker.Answer) : Tucker.Answer :=
  let (x, a) := input
  if x.valid .strongSquare then
    match a with
    | .boundaryViolation p q => .boundaryViolation (decodePoint x p) (decodePoint x q)
    | .signCluster ps => .signCluster (Tucker.selectCluster x (ps.map (decodePoint x)))
    | .invalidInstance | .complementary _ _ => .invalidInstance
  else .invalidInstance

private theorem attachedPoint_valid {x : Tucker.Instance} {c : BooleanCircuit} {p : Bits}
    (valid : Tucker.pointValid (attachLabel (x, c)) p = true) :
    p.length = c.inputWidth ∧ ∀ v ∈ decodeSlots (gridBounds x) p, v ≤ 7 := by
  simp only [Tucker.pointValid, Bool.and_eq_true, beq_iff_eq, attachedCoordinates] at valid
  refine ⟨valid.1, ?_⟩
  intro v member
  obtain ⟨i, index⟩ := List.getElem?_of_mem member
  have inBounds : i < (gridBounds x).length := by simpa only [decodeSlots_length] using (List.getElem?_eq_some_iff.mp index).1
  let k := (gridBounds x)[i]
  have atIndex : (v, k) ∈ (decodeSlots (gridBounds x) p).zip (gridBounds x) :=
    List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨index, List.getElem?_eq_getElem inBounds⟩)
  have fit := of_decide_eq_true (List.all_eq_true.mp valid.2 _ atIndex)
  rwa [gridBounds_seven x k (List.getElem_mem inBounds)] at fit

private theorem attachedNear {x : Tucker.Instance} {c : BooleanCircuit} {p q : Bits}
    (close : Tucker.near (attachLabel (x, c)) p q = true) :
    let a := decodeSlots (gridBounds x) p
    let b := decodeSlots (gridBounds x) q
    ∀ i : Nat, a[i]?.getD 0 ≤ b[i]?.getD 0 + 1 := by
  simp only [Tucker.near, attachedCoordinates] at close
  let a := decodeSlots (gridBounds x) p
  let b := decodeSlots (gridBounds x) q
  change ∀ i : Nat, a[i]?.getD 0 ≤ b[i]?.getD 0 + 1
  intro i
  by_cases present : i < (gridBounds x).length
  · have ha : i < a.length := by simpa only [a, decodeSlots_length] using present
    have hb : i < b.length := by simpa only [b, decodeSlots_length] using present
    have pair : (a[i], b[i]) ∈ a.zip b :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb⟩)
    have cmp := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp close _ pair)).1
    simpa only [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] using of_decide_eq_true cmp
  · have noneA : a[i]? = none := List.getElem?_eq_none (by simpa only [a, decodeSlots_length] using Nat.le_of_not_gt present)
    simp only [noneA, Option.getD_none, Nat.zero_le]

private theorem attachedAntipodal {x : Tucker.Instance} {c : BooleanCircuit} {p q : Bits}
    (opposite : Tucker.antipodalPair (attachLabel (x, c)) p q = true) :
    let a := decodeSlots (gridBounds x) p
    let b := decodeSlots (gridBounds x) q
    b = a.map (7 - ·) ∧ (0 ∈ a ∨ 7 ∈ a) := by
  simp only [Tucker.antipodalPair, attachedCoordinates, Bool.and_eq_true] at opposite
  change _ ∧ _ at opposite
  let a := decodeSlots (gridBounds x) p
  let b := decodeSlots (gridBounds x) q
  change b = a.map (7 - ·) ∧ _
  constructor
  · have dims : (gridBounds x).length = (a.map (7 - ·)).length := by simp [a, decodeSlots_length]
    apply List.ext_getElem (show b.length = (a.map (7 - ·)).length by rw [← dims]; exact decodeSlots_length ..)
    intro i ib im
    have within : i < (gridBounds x).length := by simpa only [b, decodeSlots_length] using ib
    have ia : i < a.length := by simpa only [a, decodeSlots_length] using within
    have triple : ((a[i], b[i]), (gridBounds x)[i]) ∈ (a.zip b).zip (gridBounds x) :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨List.getElem?_zip_eq_some.mpr
        ⟨List.getElem?_eq_getElem ia, List.getElem?_eq_getElem ib⟩, List.getElem?_eq_getElem within⟩)
    have eq := beq_iff_eq.mp (List.all_eq_true.mp opposite.1 _ triple)
    rw [gridBounds_seven x _ (List.getElem_mem within)] at eq
    change a[i] + b[i] = 7 at eq
    rw [List.getElem_map]
    omega
  · obtain ⟨⟨value, bound⟩, member, edge⟩ := List.any_eq_true.mp opposite.2
    obtain ⟨inside, bMem⟩ := List.of_mem_zip member
    rw [gridBounds_seven x bound bMem] at edge
    simp only [Bool.or_eq_true] at edge
    rcases edge with zero | seven
    · exact Or.inl (beq_iff_eq.mp zero ▸ inside)
    · exact Or.inr (beq_iff_eq.mp seven ▸ inside)

private theorem clusterRecovered {x : Tucker.Instance} {c : BooleanCircuit} {points : List Bits}
    (valid : x.valid .strongSquare = true)
    (labels : ∀ p, p.length = c.inputWidth → c.eval p = labelBits (x, p))
    (inGrid : ∀ p ∈ points, Tucker.pointValid (attachLabel (x, c)) p = true)
    (close : ∀ p ∈ points, ∀ q ∈ points, Tucker.near (attachLabel (x, c)) p q = true)
    (signs : Tucker.coversSigns (attachLabel (x, c)) points = true) :
    Tucker.IsSolution .strongSquare x (.signCluster (Tucker.selectCluster x (points.map (decodePoint x)))) := by
  let steps := (squarePlan x).steps
  let view (p : Bits) := squarePoint x (decodeSlots (gridBounds x) p)
  let samples := points.map view
  have width := (sourceLayout valid).2
  have lift (p : FoldedSquare) (mem : p ∈ samples) :
      foldBounds (squarePlan x).foldedLast steps.length p ∧
        foldBounds (squarePlan x).foldedLast steps.length (swapFoldedSquare p) := by
    obtain ⟨bits, sample, rfl⟩ := List.mem_map.mp mem
    exact squarePoint_bounds (decodeSlots_length ..) (attachedPoint_valid (inGrid bits sample)).2
  have distances (p : FoldedSquare) (hp : p ∈ samples) (q : FoldedSquare) (hq : q ∈ samples) :
      foldNear p q ∧ foldNear (swapFoldedSquare p) (swapFoldedSquare q) := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
    exact squarePoint_near (attachedNear (close a ha b hb))
  have cover : signCovering (foldSquareLabel (sourceSign x) steps) samples := by
    intro a
    let slot := axisIndex (axisIndex baseIndex steps) steps a
    have fits : slot < (gridBounds x).length := by
      rw [gridBounds_length]
      have b := axisIndex_fits (axisIndex_fits (by intro b; cases b <;> decide : ∀ b : Bool, baseIndex b < 2) steps) steps a
      change slot < steps.length + (steps.length + 2) at b
      change slot < 2 + 2 * steps.length
      omega
    have read (p : Bits) (mem : p ∈ points) :
        foldSquareLabel (sourceSign x) steps (view p) a = Tucker.signAt (attachLabel (x, c)) p slot := by
      rw [← labelBits_axis x p width a]
      change _ = (c.eval p)[slot]?.getD false
      rw [labels p (attachedPoint_valid (inGrid p mem)).1]
    obtain ⟨p, hp, yes⟩ := (Tucker.coversSigns_iff _ _).mp signs slot fits true
    obtain ⟨q, hq, no⟩ := (Tucker.coversSigns_iff _ _).mp signs slot fits false
    exact ⟨⟨view p, List.mem_map_of_mem hp, (read p hp).trans yes⟩, view q, List.mem_map_of_mem hq, (read q hq).trans no⟩
  obtain ⟨covered, _, near⟩ := foldSquareLabel_recovers (sourceSign x) (squarePlan_chain x) samples
    (fun p m => (lift p m).1) (fun p m => (lift p m).2)
    (fun p hp q hq => (distances p hp q hq).1) (fun p hp q hq => (distances p hp q hq).2) cover
  let flat := samples.map (decodeSquare steps)
  have projected : points.map (decodePoint x) = flat.map (sourceBits x) := by
    simp only [flat, samples, List.map_map, Function.comp_def]
    exact List.map_congr_left (fun p _ => decodePoint_eq x p)
  rw [projected]
  have dims : x.bounds.length = 2 := by rw [(sourceLayout valid).1]; rfl
  have result : Tucker.coversSigns x (flat.map (sourceBits x)) = true := by
    apply (Tucker.coversSigns_iff x _).mpr
    intro i idx sign
    have which : ∃ a : Bool, baseIndex a = i := by
      rw [dims] at idx
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    obtain ⟨a, rfl⟩ := which
    obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := covered a
    cases sign
    · exact ⟨sourceBits x q, List.mem_map_of_mem hq, no⟩
    · exact ⟨sourceBits x p, List.mem_map_of_mem hp, yes⟩
  obtain ⟨count, subset, coverResult⟩ := Tucker.selectCluster_correct (by omega) result
  refine Tucker.signCluster_solution valid rfl count ?_ ?_ coverResult
  · intro p member
    obtain ⟨xy, _, rfl⟩ := List.mem_map.mp (subset p member)
    exact sourcePoint_valid valid xy
  · intro p hp q hq
    obtain ⟨xy, ha, rfl⟩ := List.mem_map.mp (subset p hp)
    obtain ⟨uv, hb, rfl⟩ := List.mem_map.mp (subset q hq)
    exact sourcePoint_near valid xy uv (near xy ha uv hb) (near uv hb xy ha)

private theorem boundaryRecovered {x : Tucker.Instance} {c : BooleanCircuit} {p q : Bits}
    (valid : x.valid .strongSquare = true)
    (labels : ∀ a, a.length = c.inputWidth → c.eval a = labelBits (x, a))
    (pValid : Tucker.pointValid (attachLabel (x, c)) p = true) (qValid : Tucker.pointValid (attachLabel (x, c)) q = true)
    (opposite : Tucker.antipodalPair (attachLabel (x, c)) p q = true)
    (mismatch : (c.eval p).map Bool.not ≠ c.eval q) :
    Tucker.IsSolution .strongSquare x (.boundaryViolation (decodePoint x p) (decodePoint x q)) := by
  let steps := (squarePlan x).steps
  let last := (squarePlan x).foldedLast
  let a := squarePoint x (decodeSlots (gridBounds x) p)
  let b := squarePoint x (decodeSlots (gridBounds x) q)
  have ⟨reflected, edge⟩ := attachedAntipodal opposite
  have geometry : b = reflectFoldedAxis last (reflectStrip last) a := by
    change squarePoint x (decodeSlots (gridBounds x) q) = _
    rw [reflected]
    exact squarePoint_reflect (decodeSlots_length ..)
  have width := (sourceLayout valid).2
  have labelP := labels p (attachedPoint_valid pValid).1
  have labelQ := labels q (attachedPoint_valid qValid).1
  have output : (c.eval p).length = (gridBounds x).length := by rw [labelP, labelBits_length x p width]
  have size : ((c.eval p).map Bool.not).length = (c.eval q).length := by
    rw [List.length_map, BooleanCircuit.eval_length, BooleanCircuit.eval_length]
  have bad : ∃ i < (gridBounds x).length, (c.eval q)[i]?.getD false ≠ !((c.eval p)[i]?.getD false) := by
    by_contra absent
    push Not at absent
    apply mismatch
    apply List.ext_getElem size
    intro i hp hq
    have inOutput : i < (c.eval p).length := by simpa only [List.length_map] using hp
    have equal := absent i (output ▸ inOutput)
    rw [List.getElem?_eq_getElem inOutput, List.getElem?_eq_getElem hq, Option.getD_some, Option.getD_some] at equal
    rw [List.getElem_map, ← equal]
  obtain ⟨i, slot, differs⟩ := bad
  have index : i < steps.length + (steps.length + 2) := by
    rw [gridBounds_length] at slot
    change i < 2 + 2 * steps.length at slot
    omega
  obtain ⟨axis, eq⟩ := squareAxis_surjective steps i index
  rw [← eq, labelP, labelQ, labelBits_axis x p width axis, labelBits_axis x q width axis] at differs
  change foldSquareLabel (sourceSign x) steps b axis ≠ !(foldSquareLabel (sourceSign x) steps a axis) at differs
  rw [geometry] at differs
  obtain ⟨xFits, yFits⟩ := squarePoint_bounds (decodeSlots_length (gridBounds x) p) (attachedPoint_valid pValid).2
  obtain ⟨xp, yp, boundary, mirror, base, violation⟩ := foldSquareLabel_boundary_recovers (sourceSign x)
    (squarePlan_chain x) a xFits yFits (squarePoint_on_boundary edge) axis differs
  let xy := decodeSquare steps a
  let uv := decodeSquare steps b
  let wide := evenWidthLast (squarePlan x).sourceLast
  have across : uv = (wide - xy.1, wide - xy.2) := by rw [show uv = decodeSquare steps b from rfl, geometry]; exact mirror
  rw [decodePoint_eq x p, decodePoint_eq x q]
  change Tucker.IsSolution .strongSquare x (.boundaryViolation (sourceBits x xy) (sourceBits x uv))
  have pointP := sourcePoint_valid valid xy
  have pointQ := sourcePoint_valid valid uv
  have wp := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pointP).1
  have wq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pointQ).1
  have cutoff : (Tucker.Answer.boundaryViolation (sourceBits x xy) (sourceBits x uv)).encodedLength ≤ x.cutoff := by
    simp only [Tucker.Answer.encodedLength, Tucker.Instance.cutoff, wp, wq]
    nlinarith
  have anti : Tucker.antipodalPair x (sourceBits x xy) (sourceBits x uv) = true := by
    rw [across]
    exact sourcePoint_antipodal valid xy xp yp boundary
  have mismatch : ((x.labeling.eval (sourceBits x xy)).map Bool.not) ≠ x.labeling.eval (sourceBits x uv) := by
    intro same
    have fits : baseIndex base < (sourceLabels x xy).length := by
      rw [sourceLabels, BooleanCircuit.eval_length, width]
      cases base <;> decide
    have equal := congrArg (fun bits : Bits => bits[baseIndex base]?.getD false) same
    change ((sourceLabels x xy).map Bool.not)[baseIndex base]?.getD false = _ at equal
    rw [List.getElem?_map, List.getElem?_eq_getElem fits, Option.map_some, Option.getD_some] at equal
    apply violation
    rw [← across]
    change _ = !((sourceLabels x xy)[baseIndex base]?.getD false)
    rw [List.getElem?_eq_getElem fits, Option.getD_some]
    exact equal.symm
  simp [Tucker.IsSolution, Tucker.checkWith, valid, cutoff, pointP, pointQ, anti, Tucker.oppositeLabels,
    Tucker.Variant.usesSigns, mismatch]

theorem recoverFolded_correct {x : Tucker.Instance} {c : BooleanCircuit} (targetValid : NDStrongTucker.valid (attachLabel (x, c)) = true)
    (labels : ∀ p, p.length = c.inputWidth → c.eval p = labelBits (x, p))
    (answer : Tucker.Answer) (solution : NDStrongTucker.IsSolution (attachLabel (x, c)) answer) :
    Tucker.IsSolution .strongSquare x (recoverFolded (x, answer)) := by
  by_cases good : x.valid .strongSquare = true
  · cases answer with
    | invalidInstance => simp [NDStrongTucker.IsSolution, NDStrongTucker.check, targetValid] at solution
    | complementary _ _ => simp [NDStrongTucker.IsSolution, NDStrongTucker.check, Tucker.checkWith, Tucker.Variant.usesSigns] at solution
    | boundaryViolation p q =>
      simp only [NDStrongTucker.IsSolution, NDStrongTucker.check, Tucker.checkWith, Bool.and_eq_true, Bool.not_eq_true',
        Tucker.oppositeLabels, Tucker.Variant.usesSigns, ↓reduceIte, beq_eq_false_iff_ne] at solution
      have result := boundaryRecovered good labels solution.2.1.1.1.2 solution.2.1.1.2 solution.2.1.2 solution.2.2
      simpa only [recoverFolded, good, ↓reduceIte] using result
    | signCluster points =>
      simp only [NDStrongTucker.IsSolution, NDStrongTucker.check, Tucker.checkWith, Bool.and_eq_true] at solution
      have result := clusterRecovered good labels (List.all_eq_true.mp solution.2.1.1.2)
        (fun p hp q hq => List.all_eq_true.mp (List.all_eq_true.mp solution.2.1.2 p hp) q hq) solution.2.2
      simpa only [recoverFolded, good, ↓reduceIte] using result
  · cases answer <;> simp [recoverFolded, Tucker.IsSolution, Tucker.checkWith, good]

end TFNP.StrongTuckerFolding
