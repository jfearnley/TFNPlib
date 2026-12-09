import TFNP.Reductions.EndOfLineToStrongSperner.BrouwerRefinement
import TFNP.Reductions.EndOfLineToStrongSperner.GridBoxes
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarPathColor

/-! # The refined planar coloring satisfies Strong Sperner's face rules -/

namespace TFNP.PlanarPath

def refinementSide (x : EndOfLine.Instance) : Nat := 16*planarSide x

def pathRefinementVector (x : EndOfLine.Instance) (p : GridPoint) : ColorWeights :=
  interpolateAt 16 (fun q => scaledPathColor (x,q)) p

def refinedPathSign (input : EndOfLine.Instance × GridPoint × Bool) : Bool :=
  let (x,p,vertical) := input
  let coordinate := if vertical then p.y else p.x
  if coordinate == 0 then true
  else if coordinate == refinementSide x then false
  else 0 ≤ (pathRefinementVector x p).component vertical

private theorem fineCoordinate (k : Nat) : (k : Int) - 16 * (k/16 : Nat) = (k%16 : Nat) := by
  have h := Nat.mod_add_div k 16
  omega

private theorem fineCoordinate_mul (k : Nat) : (16*k)/16 = k := by omega

private theorem zeroWeight (color : BrouwerColor) : weightTarget color 0 = ⟨0,0,0⟩ := by
  cases color <;> rfl

private theorem interpolate_column (t : Int) (a b c d : BrouwerColor) :
    (interpolate 16 0 t a b c d).horizontal = 16*(16-t)*a.component false + 16*t*c.component false := by
  simp only [interpolate,sub_zero,zero_mul,zeroWeight]
  cases a <;> cases c <;> simp [ColorWeights.horizontal,ColorWeights.add,weightTarget,BrouwerColor.component] <;> ring

private theorem interpolate_row (t : Int) (a b c d : BrouwerColor) :
    (interpolate 16 t 0 a b c d).vertical = (16-t)*16*a.component true + t*16*b.component true := by
  simp only [interpolate,sub_zero,mul_zero,zeroWeight]
  cases a <;> cases b <;> simp [ColorWeights.vertical,ColorWeights.add,weightTarget,BrouwerColor.component] <;> ring

private theorem pathRefinementVector_horizontal_face (x : EndOfLine.Instance) (p : GridPoint) :
    (p.x = 0 → 0 ≤ (pathRefinementVector x p).horizontal) ∧
    (p.x = refinementSide x → (pathRefinementVector x p).horizontal ≤ 0) := by
  have side : 0 < planarSide x := by unfold planarSide; positivity
  let y := p.y/16
  let t : Int := (p.y%16 : Nat)
  have bounds : 0 ≤ t ∧ t < 16 := by unfold t; omega
  have onFace (k : Nat) (e : p.x = 16*k) : pathRefinementVector x p =
      interpolate 16 0 t (scaledPathColor (x,⟨k,y⟩)) (scaledPathColor (x,⟨k+1,y⟩))
        (scaledPathColor (x,⟨k,y+1⟩)) (scaledPathColor (x,⟨k+1,y+1⟩)) := by
    unfold pathRefinementVector interpolateAt interpolateSquare
    change interpolate 16 ((p.x : Int)-16*(p.x/16 : Nat)) ((p.y : Int)-16*(p.y/16 : Nat)) _ _ _ _ = _
    rw [fineCoordinate,fineCoordinate,e,Nat.mul_mod_right,fineCoordinate_mul]
    rfl
  constructor
  · intro atZero
    rw [onFace 0 (by simpa using atZero),scaledPathColor_left _ _ (Nat.succ_pos y)]
    by_cases bottom : y = 0
    · rw [bottom,scaledPathColor_bottom]
      simp [interpolate_column,BrouwerColor.component]; omega
    · rw [scaledPathColor_left _ _ (Nat.pos_of_ne_zero bottom)]
      simp [interpolate_column,BrouwerColor.component]; omega
  · intro atEnd
    rw [onFace (planarSide x) atEnd,scaledPathColor_right _ _ (Nat.succ_pos y)]
    by_cases bottom : y = 0
    · rw [bottom,scaledPathColor_bottom]
      simp [interpolate_column,BrouwerColor.component]; omega
    · rw [scaledPathColor_right _ _ (Nat.pos_of_ne_zero bottom)]
      simp [interpolate_column,BrouwerColor.component]; omega

private theorem pathRefinementVector_vertical_face (x : EndOfLine.Instance) (p : GridPoint) :
    (p.y = 0 → 0 ≤ (pathRefinementVector x p).vertical) ∧
    (p.y = refinementSide x → (pathRefinementVector x p).vertical ≤ 0) := by
  have side : 0 < planarSide x := by unfold planarSide; positivity
  let x0 := p.x/16
  let t : Int := (p.x%16 : Nat)
  have bounds : 0 ≤ t ∧ t < 16 := by unfold t; omega
  have onFace (k : Nat) (e : p.y = 16*k) : pathRefinementVector x p =
      interpolate 16 t 0 (scaledPathColor (x,⟨x0,k⟩)) (scaledPathColor (x,⟨x0+1,k⟩))
        (scaledPathColor (x,⟨x0,k+1⟩)) (scaledPathColor (x,⟨x0+1,k+1⟩)) := by
    unfold pathRefinementVector interpolateAt interpolateSquare
    change interpolate 16 ((p.x : Int)-16*(p.x/16 : Nat)) ((p.y : Int)-16*(p.y/16 : Nat)) _ _ _ _ = _
    rw [fineCoordinate,fineCoordinate,e,Nat.mul_mod_right,fineCoordinate_mul]
    rfl
  constructor
  · intro atZero
    rw [onFace 0 (by simpa using atZero),scaledPathColor_bottom,scaledPathColor_bottom]
    simp [interpolate_row,BrouwerColor.component]; omega
  · intro atEnd
    rw [onFace (planarSide x) atEnd,scaledPathColor_top _ _ (Nat.succ_pos x0)]
    by_cases left : x0 = 0
    · rw [left,scaledPathColor_left _ _ side]
      simp [interpolate_row,BrouwerColor.component]; omega
    · rw [scaledPathColor_top _ _ (Nat.pos_of_ne_zero left)]
      simp [interpolate_row,BrouwerColor.component]; omega

private theorem signs_sound (x : EndOfLine.Instance) (p : GridPoint) (vertical : Bool) :
    (refinedPathSign (x,p,vertical) = true → 0 ≤ (pathRefinementVector x p).component vertical) ∧
    (refinedPathSign (x,p,vertical) = false → (pathRefinementVector x p).component vertical ≤ 0) := by
  have h := pathRefinementVector_horizontal_face x p
  have v := pathRefinementVector_vertical_face x p
  have simple (k : Nat) (r : Int)
      (lo : k = 0 → 0 ≤ r) (hi : k = refinementSide x → r ≤ 0) :
      let b : Bool := if k == 0 then true else if k == refinementSide x then false else 0 ≤ r
      (b = true → 0 ≤ r) ∧ (b = false → r ≤ 0) := by
    by_cases start : k = 0
    · simp [start,lo start]
    · by_cases endFace : k = refinementSide x
      · have endNonzero : refinementSide x ≠ 0 := endFace ▸ start
        simp [endFace,endNonzero,hi endFace]
      · simp only [beq_iff_eq,start,endFace,↓reduceIte,decide_eq_true_eq,decide_eq_false_iff_not]
        exact ⟨id,le_of_not_ge⟩
  cases vertical
  · exact simple _ _ h.1 h.2
  · exact simple _ _ v.1 v.2

def coarseCell (x : EndOfLine.Instance) (points : List GridPoint) : GridPoint :=
  let minimum := cellLower points
  let last := planarSide x-1
  ⟨min (minimum.x/16) last,min (minimum.y/16) last⟩

/-- Weak signs in a fine-grid sample recover a trichromatic coarse square. -/
theorem refinedPathSign_coarseCell (x : EndOfLine.Instance) (points : List GridPoint)
    (bounds : ∀ p ∈ points, p.x ≤ refinementSide x ∧ p.y ≤ refinementSide x)
    (near : ∀ p ∈ points, ∀ q ∈ points, closeGridPoints p q)
    (covers : ∀ axis : Bool, (∃ p ∈ points, refinedPathSign (x,p,axis) = true) ∧
      (∃ p ∈ points, refinedPathSign (x,p,axis) = false)) :
    let b := coarseCell x points
    b.x < planarSide x ∧ b.y < planarSide x ∧
      ∀ c : BrouwerColor, c ∈ [scaledPathColor (x,b),scaledPathColor (x,⟨b.x+1,b.y⟩),
        scaledPathColor (x,⟨b.x,b.y+1⟩),scaledPathColor (x,⟨b.x+1,b.y+1⟩)] := by
  have nonempty : points ≠ [] := by
    obtain ⟨p,member,_⟩ := (covers false).1
    rintro rfl
    cases member
  let minimum := cellLower points
  let last := planarSide x-1
  have sidePos : 0 < planarSide x := by unfold planarSide; positivity
  have lastLt : last < planarSide x := by unfold last; omega
  let base : GridPoint := ⟨min (minimum.x/16) last,min (minimum.y/16) last⟩
  have within (p : GridPoint) (member : p ∈ points) : inRefinementBox 16 base p := by
    have fits := cellLower_fits points nonempty near p member
    change minimum.x ≤ p.x ∧ p.x ≤ minimum.x+1 ∧ minimum.y ≤ p.y ∧ p.y ≤ minimum.y+1 at fits
    have sides := bounds p member
    unfold refinementSide at sides
    have interval (a b : Nat) (lo : a ≤ b) (hi : b ≤ a+1) (bound : b ≤ 16*planarSide x) :
        16*min (a/16) last ≤ b ∧ b ≤ 16*(min (a/16) last+1) := by
      have lastEq : last+1 = planarSide x := by omega
      omega
    exact ⟨(interval _ _ fits.1 fits.2.1 sides.1).1,(interval _ _ fits.1 fits.2.1 sides.1).2,
      (interval _ _ fits.2.2.1 fits.2.2.2 sides.2).1,(interval _ _ fits.2.2.1 fits.2.2.2 sides.2).2⟩
  have distance (p : GridPoint) (hp : p ∈ points) (q : GridPoint) (hq : q ∈ points) : refinementClose p q := by
    have h := near p hp q hq
    simp only [refinementClose,abs_le]
    unfold closeGridPoints at h
    omega
  have weak (axis : Bool) :
      (∃ p ∈ points, 0 ≤ (pathRefinementVector x p).component axis) ∧
      (∃ p ∈ points, (pathRefinementVector x p).component axis ≤ 0) := by
    obtain ⟨⟨p,hp,pos⟩,⟨q,hq,neg⟩⟩ := covers axis
    exact ⟨⟨p,hp,(signs_sound x p axis).1 pos⟩,⟨q,hq,(signs_sound x q axis).2 neg⟩⟩
  exact ⟨(min_le_right ..).trans_lt lastLt,(min_le_right ..).trans_lt lastLt,
    allColors_of_signCover (fun q => scaledPathColor (x,q)) base points within distance weak⟩

theorem refinedPathSign_square (x : EndOfLine.Instance) (points : List GridPoint)
    (bounds : ∀ p ∈ points, p.x ≤ refinementSide x ∧ p.y ≤ refinementSide x)
    (near : ∀ p ∈ points, ∀ q ∈ points, closeGridPoints p q)
    (covers : ∀ axis : Bool, (∃ p ∈ points, refinedPathSign (x,p,axis) = true) ∧
      (∃ p ∈ points, refinedPathSign (x,p,axis) = false)) :
    ∃ b : GridPoint, b.x < planarSide x ∧ b.y < planarSide x ∧
      ∀ c : BrouwerColor, c ∈ [scaledPathColor (x,b),scaledPathColor (x,⟨b.x+1,b.y⟩),
        scaledPathColor (x,⟨b.x,b.y+1⟩),scaledPathColor (x,⟨b.x+1,b.y+1⟩)] :=
  ⟨coarseCell x points,refinedPathSign_coarseCell x points bounds near covers⟩

end TFNP.PlanarPath
