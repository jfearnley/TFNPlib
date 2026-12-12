import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AveragingSlices
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SmoothedHat

/-!
# Exact tent integrals on a unit cell

On a cell, only the two endpoint tents contribute. Their integrals
are the cell width times their values at the midpoint. Their
derivative integrals are the cell width times the constant slopes.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

private theorem tentPrimitive_neg_half (x : Rat) (lo : -1 ≤ x) (hi : x ≤ 0) :
    tentPrimitive x = (x+1)^2/2 := by
  have positive : 0 ≤ x+1 := by linarith only [lo]
  have negative : x-1 ≤ 0 := by linarith only [hi]
  simp [tentPrimitive,integratedPositivePart,positivePart,max_eq_right positive,
    max_eq_left hi,max_eq_left negative]

private theorem tentPrimitive_pos_half (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 1) :
    tentPrimitive x = (x+1)^2/2 - x^2 := by
  have positive : 0 ≤ x+1 := by linarith only [lo]
  have negative : x-1 ≤ 0 := by linarith only [hi]
  simp [tentPrimitive,integratedPositivePart,positivePart,max_eq_right positive,
    max_eq_right lo,max_eq_left negative]
  ring

noncomputable def Slice.tentValue (s : Slice) (k : Int) : Rat :=
  if k = s.cell then 1-(s.midpoint-s.cell)
  else if k = s.cell+1 then s.midpoint-s.cell else 0

noncomputable def Slice.tentSlope (s : Slice) (k : Int) : Rat :=
  if k = s.cell then -1 else if k = s.cell+1 then 1 else 0

theorem Slice.InInterval.tent_integrals {s : Slice} {lo hi : Rat} (h : s.InInterval lo hi) (k : Int) :
    tentPrimitive (s.hi-k)-tentPrimitive (s.lo-k) = s.width*s.tentValue k ∧
      tent (s.hi-k)-tent (s.lo-k) = s.width*s.tentSlope k := by
  have left : (s.cell : Rat) ≤ s.lo := h.lowerCell
  have right : s.hi ≤ (s.cell : Rat)+1 := h.upperCell
  have ordered := h.positive
  by_cases lower : k = s.cell
  · subst k
    have domain (z : Rat) (z0 : s.cell ≤ z) (z1 : z ≤ (s.cell : Rat)+1) :
        0 ≤ z-s.cell ∧ z-s.cell ≤ 1 := ⟨by linarith only [z0],by linarith only [z1]⟩
    obtain ⟨a0,a1⟩ := domain s.lo left (by linarith only [ordered,right])
    obtain ⟨b0,b1⟩ := domain s.hi (by linarith only [ordered,left]) right
    constructor
    · rw [tentPrimitive_pos_half _ b0 b1,tentPrimitive_pos_half _ a0 a1]
      simp only [Slice.width,Slice.tentValue,↓reduceIte,Slice.midpoint]
      ring
    · rw [tent_eq,tent_eq,abs_of_nonneg b0,abs_of_nonneg a0,
        max_eq_right (sub_nonneg.mpr b1),max_eq_right (sub_nonneg.mpr a1)]
      simp only [Slice.width,Slice.tentSlope,↓reduceIte]
      ring
  · by_cases upper : k = s.cell+1
    · subst k
      have different : s.cell+1 ≠ s.cell := by omega
      have domain (z : Rat) (z0 : s.cell ≤ z) (z1 : z ≤ (s.cell : Rat)+1) :
          -1 ≤ z-((s.cell+1 : Int) : Rat) ∧ z-((s.cell+1 : Int) : Rat) ≤ 0 := by
        push_cast
        exact ⟨by linarith only [z0],by linarith only [z1]⟩
      obtain ⟨a0,a1⟩ := domain s.lo left (by linarith only [ordered,right])
      obtain ⟨b0,b1⟩ := domain s.hi (by linarith only [ordered,left]) right
      constructor
      · rw [tentPrimitive_neg_half _ b0 b1,tentPrimitive_neg_half _ a0 a1]
        simp only [Slice.width,Slice.tentValue,ite_eq_right different,↓reduceIte,Slice.midpoint,
          Int.cast_add,Int.cast_one]
        ring
      · rw [tent_eq,tent_eq,abs_of_nonpos b1,abs_of_nonpos a1,
          max_eq_right (by linarith only [b0]),max_eq_right (by linarith only [a0])]
        simp only [Slice.width,Slice.tentSlope,ite_eq_right different,↓reduceIte,mul_one]
        ring
    · have beyond : k+1 ≤ s.cell ∨ s.cell+2 ≤ k := by omega
      have tentNeg (z : Rat) (bound : z ≤ -1) : tent z = 0 := by
        rw [tent_eq,abs_of_nonpos (by linarith only [bound]),max_eq_left (by linarith only [bound])]
      have tentPos (z : Rat) (bound : 1 ≤ z) : tent z = 0 := by
        rw [tent_eq,abs_of_nonneg (by linarith only [bound]),max_eq_left (by linarith only [bound])]
      simp only [Slice.tentValue,Slice.tentSlope,ite_eq_right lower,ite_eq_right upper,mul_zero]
      rcases beyond with before | after
      · have before' : (k : Rat)+1 ≤ s.cell := by exact_mod_cast before
        have a : 1 ≤ s.lo-k := by linarith only [before',left]
        have b : 1 ≤ s.hi-k := by linarith only [before',left,ordered]
        simp [tentPrimitive_of_one_le _ a,tentPrimitive_of_one_le _ b,tentPos _ a,tentPos _ b]
      · have after' : (s.cell : Rat)+2 ≤ k := by exact_mod_cast after
        have a : s.lo-k ≤ -1 := by linarith only [after',right,ordered]
        have b : s.hi-k ≤ -1 := by linarith only [after',right]
        simp [tentPrimitive_of_le_neg_one _ a,tentPrimitive_of_le_neg_one _ b,tentNeg _ a,tentNeg _ b]

theorem averagedTent_slice_sum (radius x : Rat) (k : Int) (positive : 0 < radius)
    (short : 2*radius ≤ 1) :
    let dz := slices (x-radius) (x+radius)
    averagedTent radius (x-k) = ((dz.map fun s => s.width*s.tentValue k).sum)/(2*radius) ∧
      averagedTentSlope radius (x-k) = ((dz.map fun s => s.width*s.tentSlope k).sum)/(2*radius) := by
  let lo := x-radius
  let hi := x+radius
  let i := ⌊lo⌋
  let cut := (i : Rat)+1
  have widthPos : lo < hi := by dsimp only [lo,hi]; linarith only [positive]
  have widthSmall : hi-lo ≤ 1 := by dsimp only [lo,hi]; linarith only [short]
  have each (s : Slice) (h : s ∈ slices lo hi) :=
    (slices_in_interval lo hi widthPos widthSmall s h).tent_integrals k
  have upper : x-k+radius = hi-k := by dsimp only [hi]; ring
  have lower : x-k-radius = lo-k := by dsimp only [lo]; ring
  change averagedTent radius (x-k) = _ ∧ averagedTentSlope radius (x-k) = _
  rw [averagedTent,averagedTentSlope,upper,lower]
  by_cases bound : hi ≤ cut
  · let s : Slice := ⟨i,lo,hi⟩
    have shape : slices lo hi = [s] := by
      dsimp only [slices,i,cut,s] at bound ⊢
      rw [ite_eq_left bound]
    have eq := each s (by rw [shape]; simp)
    change _ = ((slices lo hi).map _).sum/(2*radius) ∧ _ = ((slices lo hi).map _).sum/(2*radius)
    rw [shape]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact ⟨congrArg (·/(2*radius)) eq.1,congrArg (·/(2*radius)) eq.2⟩
  · let a : Slice := ⟨i,lo,cut⟩
    let b : Slice := ⟨i+1,cut,hi⟩
    have shape : slices lo hi = [a,b] := by
      dsimp only [slices,i,cut,a,b] at bound ⊢
      rw [ite_eq_right bound]
    have first := each a (by rw [shape]; simp)
    have second := each b (by rw [shape]; simp)
    change _ = ((slices lo hi).map _).sum/(2*radius) ∧ _ = ((slices lo hi).map _).sum/(2*radius)
    rw [shape]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [← first.1,← second.1,← first.2,← second.2]
    dsimp only [a,b]
    constructor <;> ring

end TFNP.QuadraticKKT.StaircaseSmoothing
