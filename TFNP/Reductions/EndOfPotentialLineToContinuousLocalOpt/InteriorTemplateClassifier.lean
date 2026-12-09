module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.TemplateGain
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

/-! # Classify the templates near a straight track or one right-angle turn -/

namespace TFNP.MeteredSubdivision

public section

@[expose] def ColorTemplate.at (path : ℤ × ℤ → Bool) (x y : ℤ) : ColorTemplate :=
  ⟨staircaseColor path (x,y),staircaseColor path (x+1,y),
    staircaseColor path (x,y+1),staircaseColor path (x+1,y+1)⟩

theorem ColorTemplate.at_congr {path other : ℤ × ℤ → Bool} (x y : ℤ)
    (agrees : ∀ a b, x-2 ≤ a → a ≤ x+4 → y-2 ≤ b → b ≤ y+4 → path (a,b) = other (a,b)) :
    ColorTemplate.at path x y = ColorTemplate.at other x y := by
  simp (disch := omega) only [ColorTemplate.at,staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,
    northToEastTurn,agrees]
  rfl

/-- The five interior neighborhoods, centered at the origin. -/
@[expose] def idealTrack (shape : Fin 5) (p : ℤ × ℤ) : Bool :=
  match shape with
  | 0 => false
  | 1 => p.2 == 0
  | 2 => p.1 == 0
  | 3 => decide ((p.1 ≤ 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ 0 ≤ p.2))
  | _ => decide ((p.1 = 0 ∧ p.2 ≤ 0) ∨ (0 ≤ p.1 ∧ p.2 = 0))

private def clampOffset (x : ℤ) : ℤ := min 5 (max (-5) x)

private theorem clampOffset_range (x : ℤ) : -5 ≤ clampOffset x ∧ clampOffset x ≤ 5 := by
  unfold clampOffset
  omega

private theorem clampOffset_sign (x i : ℤ) (lo : -4 ≤ i) (hi : i ≤ 4) :
    (clampOffset x+i = 0 ↔ x+i = 0) ∧ (clampOffset x+i ≤ 0 ↔ x+i ≤ 0) ∧
      (0 ≤ clampOffset x+i ↔ 0 ≤ x+i) := by
  unfold clampOffset
  omega

private theorem idealTrack_offset (shape : Fin 5) (x y i j : ℤ)
    (ix : -4 ≤ i) (iX : i ≤ 4) (jy : -4 ≤ j) (jY : j ≤ 4) :
    idealTrack shape (clampOffset x+i,clampOffset y+j) = idealTrack shape (x+i,y+j) := by
  obtain ⟨eqX,loX,hiX⟩ := clampOffset_sign x i ix iX
  obtain ⟨eqY,loY,hiY⟩ := clampOffset_sign y j jy jY
  apply Bool.eq_iff_iff.mpr
  fin_cases shape <;>
    simp [idealTrack,beq_iff_eq,eqX,loX,hiX,eqY,loY,hiY]

private theorem idealTrack_clamp (shape : Fin 5) (x y : ℤ) :
    ColorTemplate.at (idealTrack shape) (clampOffset x) (clampOffset y) =
      ColorTemplate.at (idealTrack shape) x y := by
  have flatX (j : ℤ) (lo : -4 ≤ j) (hi : j ≤ 4) :
      idealTrack shape (clampOffset x,clampOffset y+j) = idealTrack shape (x,y+j) := by
    simpa only [add_zero] using idealTrack_offset shape x y 0 j (by decide) (by decide) lo hi
  have flatY (i : ℤ) (lo : -4 ≤ i) (hi : i ≤ 4) :
      idealTrack shape (clampOffset x+i,clampOffset y) = idealTrack shape (x+i,y) := by
    simpa only [add_zero] using idealTrack_offset shape x y i 0 lo hi (by decide) (by decide)
  simp only [ColorTemplate.at,staircaseColor,eastToNorthTurn,northToEastTurn,touchesTop,touchesBottom,
    sub_eq_add_neg,Int.add_assoc]
  norm_num only [Int.reduceAdd,Int.reduceNeg,add_zero]
  simp (disch := omega) only [idealTrack_offset shape x y,flatX,flatY]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem checkedInteriorTemplates : ∀ (shape : Fin 5) (x y : Fin 11),
    ColorTemplate.at (idealTrack shape) ((x.val : ℤ)-5) ((y.val : ℤ)-5) ∈ interiorTemplates := by
  decide +kernel

theorem idealTrack_template (shape : Fin 5) (x y : ℤ) : ColorTemplate.at (idealTrack shape) x y ∈ interiorTemplates := by
  obtain ⟨leftX,rightX⟩ := clampOffset_range x
  obtain ⟨leftY,rightY⟩ := clampOffset_range y
  let a : Fin 11 := ⟨(clampOffset x+5).toNat,by omega⟩
  let b : Fin 11 := ⟨(clampOffset y+5).toNat,by omega⟩
  have ex : (a.val : ℤ)-5 = clampOffset x := by change (((clampOffset x+5).toNat : ℕ) : ℤ)-5 = _; omega
  have ey : (b.val : ℤ)-5 = clampOffset y := by change (((clampOffset y+5).toNat : ℕ) : ℤ)-5 = _; omega
  have seen := checkedInteriorTemplates shape a b
  rwa [ex,ey,idealTrack_clamp] at seen

theorem idealTrack_template_translated (shape : Fin 5) (a b x y : ℤ) :
    ColorTemplate.at (fun p => idealTrack shape (p.1-a,p.2-b)) x y ∈ interiorTemplates := by
  have same : ColorTemplate.at (fun p => idealTrack shape (p.1-a,p.2-b)) x y =
      ColorTemplate.at (idealTrack shape) (x-a) (y-b) := by
    simp only [ColorTemplate.at,staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn]
    ring_nf
  rw [same]
  exact idealTrack_template shape _ _

end

end TFNP.MeteredSubdivision
