import TFNP.Reductions.ContinuousLocalOptToLocalOpt.DiscreteMesh

/-! # Source witness bounds for the binary local-search grid -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit LinearSystem Kuhn

theorem magnitudeSize (n : Nat) : (magnitudeWidth n).length = Rational.bitCount n := by
  rw [magnitudeWidth,Rational.bitCount]
  split
  · rfl
  · rw [List.length_cons,magnitudeSize (n/2)]
termination_by n

private theorem coordinateWidth_le (x : Instance) : (coordinateTicks x.data).length ≤ x.sizeMeasure := by
  simp only [coordinateTicks,List.length_append,List.length_cons,List.length_nil,magnitudeSize,
    Instance.sizeMeasure,Rational.encodedLength]
  omega

theorem gridRational_encodedLength (m k bits : Nat)
    (positive : 0 < m) (fits : m ≤ 2^bits) : (gridRational m k).encodedLength ≤ 8 + 4*bits := by
  let index : Fin (m+1) := ⟨min m k,Nat.lt_succ_of_le (min_le_left ..)⟩
  let p : Fin 3 → Fin (m+1) := fun _ => index
  have size := gridPoint_encodedLength positive fits p 0
  have canon := ((inUnit_iff _).mp (gridRational_inUnit m k positive)).1
  have fields := Rational.fields_of_valid (gridRational m k) canon
  have value : (gridRational m k).toRat = gridPoint m p 0 := gridRational_toRat m k
  rw [value] at fields
  have eq : gridRational m k = ⟨(gridPoint m p 0).num,(gridPoint m p 0).den⟩ :=
    congrArg₂ Rational.mk fields.1.symm fields.2.symm
  rw [eq]
  exact size

theorem pointOnDiscreteMesh_encodedLength (x : Instance) (bits : Bits) (q : Rational)
    (present : q ∈ (pointOnDiscreteMesh (x.data,bits)).coordinates) : q.encodedLength ≤ 32*x.sizeMeasure := by
  let m := discreteMesh x.data
  let width := coordinateTicks x.data
  let xs := readSlots (width,[(),(),()],bits)
  have bound (k : Nat) : (gridRational m k).encodedLength ≤ 32*x.sizeMeasure := by
    have size := gridRational_encodedLength m k width.length (discreteMesh_positive _) (discreteMesh_fits _).le
    have widthSize : width.length ≤ x.sizeMeasure := coordinateWidth_le x
    have n := one_le_measure x
    omega
  change q ∈ [gridRational m (xs[0]?.getD 0),gridRational m (xs[1]?.getD 0),gridRational m (xs[2]?.getD 0)] at present
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at present
  rcases present with rfl | rfl | rfl <;> exact bound _

end TFNP.ContinuousLocalOpt
