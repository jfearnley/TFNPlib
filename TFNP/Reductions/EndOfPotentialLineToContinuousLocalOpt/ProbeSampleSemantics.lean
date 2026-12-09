import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticBlock

/-! # The nine sample blocks read the Boolean stencil in its row order -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

private theorem colorBits_length (color : StaircaseColor) : (colorBits color).length = 5 := by
  cases color <;> rfl

private theorem colorBits_group (colors : List StaircaseColor) (i k : Nat)
    (inside : i < colors.length) (small : k < 5) :
    (colors.flatMap colorBits)[5*i+k]? = (colorBits colors[i])[k]? := by
  induction i generalizing colors with
  | zero =>
    cases colors with
    | nil => simp at inside
    | cons color rest =>
      have here : k < (colorBits color).length := by rw [colorBits_length]; exact small
      simp only [Nat.mul_zero,Nat.zero_add,List.flatMap_cons,List.getElem_cons_zero,List.getElem?_append_left here]
  | succ i ih =>
    cases colors with
    | nil => simp at inside
    | cons color rest =>
      rw [List.flatMap_cons,List.getElem?_append_right (by rw [colorBits_length,Nat.mul_succ]; omega),
        colorBits_length,Nat.mul_succ,show 5*i+5+k-5 = 5*i+k by omega]
      exact ih rest (Nat.lt_of_succ_lt_succ inside)

private theorem colorBits_bankLength (colors : List StaircaseColor) :
    (colors.flatMap colorBits).length = 5*colors.length := by
  induction colors with
  | nil => rfl
  | cons color rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,colorBits_length,ih,Nat.mul_succ,Nat.add_comm]

private theorem colorPins_reads (pins : List Nat) (values : Nat → ℚ) (colors : List StaircaseColor)
    (mapped : pins.map values = (colors.flatMap colorBits).map (fun b => if b then 1 else 0))
    (i : Nat) (hi : i < colors.length) :
    (colorPins pins i).Reads values colors[i] := by
  have size : pins.length = 5*colors.length := by
    have eq := congrArg List.length mapped
    simpa only [List.length_map,colorBits_bankLength] using eq
  have read (k : Nat) (within : k < 5) : values (pins[5*i+k]?.getD 0) = colorFlag colors[i] k := by
    have early : 5*i+k < pins.length := by rw [size]; omega
    have h := congrArg (fun list : List ℚ => list[5*i+k]?.getD 0) mapped
    simp only [List.getElem?_map,colorBits_group colors i k hi within,colorFlag,
      List.getElem?_eq_getElem early,Option.map_some,Option.getD_some] at h ⊢
    cases bitEq : (colorBits colors[i])[k]? with
    | none => simpa only [bitEq,Option.map_none,Option.getD_none,Bool.false_eq_true,↓reduceIte] using h
    | some b => simpa only [bitEq,Option.map_some,Option.getD_some] using h
  exact ⟨read 0 (by decide),read 1 (by decide),read 2 (by decide),read 3 (by decide),read 4 (by decide)⟩

theorem probeSampleGates_evaluated {ports values : Nat → ℚ} (base total doubleSide two side : Nat)
    (pins : List Nat) (path : ℤ × ℤ → Bool) (i j : ℤ)
    (center : values total = (i : ℚ)+(j : ℚ)) (size : values doubleSide = 2*(side : ℚ)) (twoVal : values two = 2)
    (flags : pins.map values = (probeOffsets.flatMap (fun offset =>
      colorBits (staircaseColor path (i+offset.1,j+offset.2)))).map (fun b => if b then 1 else 0))
    (steps : Evaluated ports values base (probeSampleGates base total doubleSide two pins)) :
    (probeSamplesMatrix base 6).Reads values (fun a b => (staircaseColor path (a,b)).height side (a,b)) i j ∧
    (probeSamplesMatrix base 7).Reads values (fun a b => (staircaseColor path (a,b)).displacement.1) i j ∧
    (probeSamplesMatrix base 8).Reads values (fun a b => (staircaseColor path (a,b)).displacement.2) i j := by
  let colors := probeOffsets.map (fun offset => staircaseColor path (i+offset.1,j+offset.2))
  let sample := fun index => sampleGates (base+9*index) total doubleSide two
    ((probeOffsetAt index).1+(probeOffsetAt index).2) (colorPins pins index)
  have mapped : pins.map values = (colors.flatMap colorBits).map (fun b => if b then 1 else 0) := by
    simpa only [colors,List.flatMap_map,Function.comp_apply] using flags
  have ncolors : colors.length = 9 := rfl
  have length (k : Nat) : (sample k).length = 9 := rfl
  unfold probeSampleGates at steps
  rw [List.range_eq_range'] at steps
  have block (k : Nat) (inside : k < 9) : Evaluated ports values (base+9*k) (sample k) :=
    Evaluated.rangeBlocks length (base := base) (first := 0)
      (by simpa only [Nat.mul_zero,Nat.add_zero] using steps) k
      (by rw [← List.range_eq_range']; exact List.mem_range.mpr inside)
  have localValues (k : Nat) (inside : k < 9) :
      let shift := probeOffsetAt k
      let a := i+shift.1
      let b := j+shift.2
      let color := staircaseColor path (a,b)
      values (base+9*k+6) = color.height side (a,b) ∧
        values (base+9*k+7) = color.displacement.1 ∧ values (base+9*k+8) = color.displacement.2 := by
    let shift := probeOffsetAt k
    have atColor : colors[k]'(ncolors ▸ inside) = staircaseColor path (i+shift.1,j+shift.2) := by
      have offset : k < probeOffsets.length := inside
      simp only [colors,shift,probeOffsetAt,List.getElem_map,List.getElem?_eq_getElem offset,Option.getD_some]
    have read := colorPins_reads pins values colors mapped k (ncolors ▸ inside)
    rw [atColor] at read
    exact sampleGates_evaluated (base+9*k) total doubleSide two side (shift.1+shift.2)
      (i+shift.1) (j+shift.2) (colorPins pins k) _ (by rw [center]; push_cast; ring) size twoVal read (block k inside)
  have a := localValues 0 (by decide)
  have b := localValues 1 (by decide)
  have c := localValues 2 (by decide)
  have d := localValues 3 (by decide)
  have e := localValues 4 (by decide)
  have f := localValues 5 (by decide)
  have g := localValues 6 (by decide)
  have h := localValues 7 (by decide)
  have l := localValues 8 (by decide)
  simp only [StencilMatrix.Reads,probeSamplesMatrix]
  simp only [probeOffsetAt,probeOffsets,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
    Int.add_zero,Int.add_neg_eq_sub,Nat.mul_zero,Nat.add_zero] at a b c d e f g h l
  exact ⟨⟨a.1,b.1,c.1,d.1,e.1,f.1,g.1,h.1,l.1⟩,
    ⟨a.2.1,b.2.1,c.2.1,d.2.1,e.2.1,f.2.1,g.2.1,h.2.1,l.2.1⟩,
    ⟨a.2.2,b.2.2,c.2.2,d.2.2,e.2.2,f.2.2,g.2.2,h.2.2,l.2.2⟩⟩

end TFNP.MeteredSubdivision
