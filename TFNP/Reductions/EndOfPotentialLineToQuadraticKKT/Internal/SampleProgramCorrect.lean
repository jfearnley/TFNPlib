import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SampleProgram
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.StaircaseSamples

/-!
# Semantics of the integer sample program

The integer cell partition is the rational unit-cell partition
written over a common denominator. The three numerators for each
rectangle agree with its height and derivative contributions.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

noncomputable def ScaledSlice.toSlice (s : ScaledSlice) (den : Nat) : Slice :=
  ⟨s.cell,(s.lo : Rat)/den,(s.hi : Rat)/den⟩

theorem scaledSlices_correct (den lo hi : Nat) (pos : 0 < den) :
    (scaledSlices den lo hi).map (fun s => s.toSlice den) =
      slices ((lo : Rat)/den) ((hi : Rat)/den) := by
  have denPos : (0 : Rat) < den := by exact_mod_cast pos
  let i := lo/den
  let seam := (i+1)*den
  have cell : ⌊(lo : Rat)/den⌋ = (i : Int) := Rat.floor_natCast_div_natCast lo den
  have cut : (seam : Rat)/den = (i : Rat)+1 := by
    dsimp only [seam]
    push_cast
    field_simp
  have test : (hi : Rat)/den ≤ (i : Rat)+1 ↔ hi ≤ seam := by
    rw [← cut, div_le_div_iff_of_pos_right denPos]
    exact Nat.cast_le
  dsimp only [scaledSlices,slices]
  rw [cell,Int.cast_natCast]
  change (if hi ≤ seam then [ScaledSlice.mk i lo hi] else
    [ScaledSlice.mk i lo seam, ScaledSlice.mk (i+1) seam hi]).map _ = _
  by_cases h : hi ≤ seam
  · rw [ite_eq_left h, ite_eq_left (test.mpr h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (fun z => h (test.mp z))]
    simp [ScaledSlice.toSlice,cut]

theorem sampleHeight_correct (source : EndOfPotentialLine.Instance) (side i j : Nat) :
    (sampleHeight source side i j : Rat) =
      heightSample side (staircasePicture source) ((i : Int),(j : Int)) := by
  unfold sampleHeight heightSample
  rw [queryColor_correct]
  cases staircaseColor (staircasePicture source) ((i : Int),(j : Int)) <;>
    simp [colorBits,StaircaseColor.height]

noncomputable def scaledVolume (x y : ScaledSlice) : Rat :=
  ((x.hi : Rat)-(x.lo : Rat))*((y.hi : Rat)-(y.lo : Rat))

theorem rectangleTerms_correct (source : EndOfPotentialLine.Instance) (side den : Nat)
    (x y : ScaledSlice) (positive : 0 < den) :
    let chart := cellSamples (heightSample side (staircasePicture source)) x.cell y.cell
    let a := (x.toSlice den).midpoint-(x.cell : Rat)
    let b := (y.toSlice den).midpoint-(y.cell : Rat)
    let term := rectangleTerms source side den x y
    let width := 2*(den : Rat)
    (term.1 : Rat)/width^2 = scaledVolume x y * chart.interpolate a b ∧
      (term.2.1 : Rat)/width = scaledVolume x y * chart.slopeX b ∧
      (term.2.2 : Rat)/width = scaledVolume x y * chart.slopeY a := by
  have denPos : (0 : Rat) < den := by exact_mod_cast positive
  dsimp only [rectangleTerms,cellSamples,ScaledSlice.toSlice,Slice.midpoint,scaledVolume,
    CellHeights.interpolate,CellHeights.slopeX,CellHeights.slopeY,blend]
  push_cast
  simp only [sampleHeight_correct,Nat.cast_add,Nat.cast_one]
  constructor
  · field_simp
  · constructor
    · field_simp; ring
    · field_simp; ring

end TFNP.QuadraticKKT.StaircaseSmoothing
