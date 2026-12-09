import TFNP.Data.GridCoordinates
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Rounding

/-! # Encoding rounded samples as inputs to the ND-Strong Tucker labeling circuit -/

namespace TFNP.NDStrongTucker

open PTime.Encoding

def rowWidth (x : Instance) : Nat := 7 * rowResolution x.bounds.length

def roundRows (width dimension : Nat) : List Nat → Bits → List Nat
  | [], _ => []
  | _ :: axes, samples => roundRow dimension (samples.take width) :: roundRows width dimension axes (samples.drop width)

theorem roundRows_length (width dimension : Nat) (axes : List Nat) (samples : Bits) :
    (roundRows width dimension axes samples).length = axes.length := by
  induction axes generalizing samples with
  | nil => rfl
  | cons _ rest ih => simp [roundRows, ih]

ptime_source_postcondition roundRows using roundRows_length

def roundedCoordinates (x : Instance) (samples : Bits) : List Nat :=
  roundRows (rowWidth x) x.bounds.length x.bounds samples

def sampleAxes (x : Instance) : List Unit :=
  x.bounds.flatMap fun _ => List.replicate (rowWidth x) ()

def roundedPoint (x : Instance) (samples : Bits) : Bits :=
  GridCoordinates.encode [(), (), ()] (roundedCoordinates x samples)

def roundedLabel (input : Instance × Bits) : Bits := input.1.labeling.eval (roundedPoint input.1 input.2)

theorem roundedCoordinates_length (x : Instance) (samples : Bits) :
    (roundedCoordinates x samples).length = x.bounds.length := roundRows_length ..

theorem roundedPoint_length (x : Instance) (samples : Bits) :
    (roundedPoint x samples).length = 3 * x.bounds.length := by
  rw [roundedPoint, GridCoordinates.encode_length, roundedCoordinates_length]
  simp [Nat.mul_comm]

theorem roundedLabel_length (input : Instance × Bits) :
    (roundedLabel input).length = input.1.labeling.outputs.length := BooleanCircuit.eval_length ..

ptime_source_postcondition roundedCoordinates using roundedCoordinates_length
ptime_source_postcondition roundedPoint using roundedPoint_length
ptime_source_postcondition roundedLabel using roundedLabel_length

theorem roundedCoordinates_fits (x : Instance) (samples : Bits) :
    ∀ k ∈ roundedCoordinates x samples, k ≤ 7 := by
  have limit (axes : List Nat) (bits : Bits) : ∀ k ∈ roundRows (rowWidth x) x.bounds.length axes bits, k ≤ 7 := by
    induction axes generalizing bits with
    | nil => simp [roundRows]
    | cons _ rest ih =>
      simp only [roundRows, List.mem_cons]
      intro k member
      rcases member with rfl | other
      · apply roundCount_le_seven (rowResolution_pos x.bounds.length)
        exact (List.count_le_length ..).trans (List.length_take_le ..)
      · exact ih _ _ other
  exact limit _ _

theorem sampleAxes_length (x : Instance) : (sampleAxes x).length = x.bounds.length * rowWidth x := by
  simp [sampleAxes, List.length_flatMap, List.map_const', List.sum_replicate]

theorem slotWidth_eq_three {x : Instance} (shape : validShape x = true) : x.slotWidth = 3 := by
  have ⟨dimensions, all⟩ := Bool.and_eq_true_iff.mp shape
  have positive : 2 ≤ x.bounds.length := of_decide_eq_true dimensions
  have magnitude : (LinearSystem.magnitudeWidth 7).length = 3 := by
    simp [LinearSystem.magnitudeWidth]
  unfold Tucker.Instance.slotWidth
  cases bounds : x.bounds with
  | nil => simp [bounds] at positive
  | cons k more =>
    have first := beq_iff_eq.mp (List.all_eq_true.mp all k (bounds.symm ▸ List.mem_cons_self))
    have rest (n : Nat) (member : n ∈ more) : n = 7 :=
      beq_iff_eq.mp (List.all_eq_true.mp all n (bounds.symm ▸ List.mem_cons_of_mem _ member))
    have fold (bs : List Nat) (isSeven : ∀ n ∈ bs, n = 7) :
        bs.foldl (fun w k => max w (LinearSystem.magnitudeWidth k).length) 3 = 3 := by
      induction bs with
      | nil => rfl
      | cons head tail ih =>
        simp only [List.foldl_cons, isSeven head List.mem_cons_self, magnitude, max_self]
        exact ih fun n hn => isSeven n (List.mem_cons_of_mem _ hn)
    simpa only [List.foldl_cons, first, magnitude, max_eq_right (by decide : 1 ≤ 3)] using fold more rest

theorem roundedPoint_coordinates {x : Instance} (shape : validShape x = true) (samples : Bits) :
    Tucker.coordinates x (roundedPoint x samples) = roundedCoordinates x samples := by
  change GridCoordinates.decode x.slotWidth x.bounds.length (roundedPoint x samples) = _
  rw [slotWidth_eq_three shape, ← roundedCoordinates_length x samples]
  exact GridCoordinates.decode_encode [(), (), ()] (roundedCoordinates x samples)
    (fun k hk => Nat.lt_succ_of_le (roundedCoordinates_fits x samples k hk))

theorem roundedPoint_valid {x : Instance} (good : valid x = true) (samples : Bits) :
    Tucker.pointValid x (roundedPoint x samples) = true := by
  have ⟨shape, circuit⟩ := Bool.and_eq_true_iff.mp good
  have ⟨_, allSeven⟩ := Bool.and_eq_true_iff.mp shape
  simp only [Tucker.Instance.valid, Bool.and_eq_true, beq_iff_eq] at circuit
  have width := circuit.1.2
  simp only [Tucker.pointValid, Bool.and_eq_true, beq_iff_eq, roundedPoint_coordinates shape]
  refine ⟨?_, ?_⟩
  · rw [roundedPoint, GridCoordinates.encode_length, roundedCoordinates_length, width, slotWidth_eq_three shape]
    rfl
  · apply List.all_eq_true.mpr
    intro (coord, bound) member
    obtain ⟨hc, hb⟩ := List.of_mem_zip member
    have h := roundedCoordinates_fits x samples coord hc
    have eq := beq_iff_eq.mp (List.all_eq_true.mp allSeven bound hb)
    exact decide_eq_true (eq.symm ▸ h)

theorem roundedCoordinates_reflect {x : Instance} {samples : Bits}
    (sized : samples.length = (sampleAxes x).length) :
    List.Forall₂ (fun a b => a + b = 7) (roundedCoordinates x (samples.map Bool.not))
      (roundedCoordinates x samples) := by
  let width := rowWidth x
  have reflect (axes : List Nat) (bits : Bits) (size : bits.length = axes.length * width) :
      List.Forall₂ (fun a b => a + b = 7) (roundRows width x.bounds.length axes (bits.map Bool.not))
        (roundRows width x.bounds.length axes bits) := by
    induction axes generalizing bits with
    | nil => exact List.Forall₂.nil
    | cons bound rest ih =>
      simp only [List.length_cons, Nat.succ_mul] at size
      have remaining : (bits.drop width).length = rest.length * width := by simp [size]
      have first : (bits.take width).length = width := by simp [List.length_take, size]
      simp only [roundRows, ← List.map_take, ← List.map_drop]
      exact List.Forall₂.cons (roundRow_reflect first) (ih _ remaining)
  exact reflect x.bounds samples (sized.trans (sampleAxes_length x))

theorem roundedCoordinates_near {x : Instance} {left right : Bits}
    (leftSize : left.length = (sampleAxes x).length) (rightSize : right.length = (sampleAxes x).length)
    (close : ∀ i < x.bounds.length,
      disagreements ((left.drop (i * rowWidth x)).take (rowWidth x))
        ((right.drop (i * rowWidth x)).take (rowWidth x)) ≤ x.bounds.length) :
    List.Forall₂ (fun a b => a ≤ b + 1 ∧ b ≤ a + 1) (roundedCoordinates x left) (roundedCoordinates x right) := by
  let width := rowWidth x
  have symmetric (a b : Bits) : disagreements a b = disagreements b a := by
    induction a generalizing b with
    | nil => simp [disagreements]
    | cons bit rest ih =>
      cases b with
      | nil => simp [disagreements]
      | cons other more => cases bit <;> cases other <;> simp_all [disagreements]
  have roundClose (axes : List Nat) (a b : Bits) (sizes : a.length = b.length)
      (each : ∀ i < axes.length,
        disagreements ((a.drop (i * width)).take width) ((b.drop (i * width)).take width) ≤ x.bounds.length) :
      List.Forall₂ (fun a b => a ≤ b + 1 ∧ b ≤ a + 1) (roundRows width x.bounds.length axes a)
        (roundRows width x.bounds.length axes b) := by
    induction axes generalizing a b with
    | nil => exact List.Forall₂.nil
    | cons bound rest ih =>
      have first := each 0 (by simp)
      simp only [Nat.zero_mul, List.drop_zero] at first
      have rowLengths : (a.take width).length = (b.take width).length := by simp [List.length_take, sizes]
      have tailLengths : (a.drop width).length = (b.drop width).length := by simp [List.length_drop, sizes]
      have later (i : Nat) (idx : i < rest.length) :
          disagreements (((a.drop width).drop (i * width)).take width)
            (((b.drop width).drop (i * width)).take width) ≤ x.bounds.length := by
        simpa only [List.drop_drop, Nat.succ_mul, Nat.add_comm] using each (i + 1) (by simpa using idx)
      exact List.Forall₂.cons ⟨roundRow_near rowLengths first,
        roundRow_near rowLengths.symm (symmetric .. ▸ first)⟩ (ih _ _ tailLengths later)
  exact roundClose x.bounds left right (leftSize.trans rightSize.symm) close

end TFNP.NDStrongTucker
