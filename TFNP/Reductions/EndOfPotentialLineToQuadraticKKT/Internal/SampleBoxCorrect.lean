import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SampleProgramCorrect

/-! # Exact evaluation of the smoothed staircase on a rational box -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

private theorem sum_rectangleTerms (source : EndOfPotentialLine.Instance) (b : ScaledBox)
    (proj : Int × Int × Int → Int) (hom : ∀ a b, proj (addTerms a b) = proj a+proj b)
    (zero : proj (0,0,0) = 0) :
    let xs := scaledSlices b.den b.xLo b.xHi
    let ys := scaledSlices b.den b.yLo b.yHi
    proj ((xs.flatMap fun x => ys.map fun y => rectangleTerms source b.side b.den x y).foldl addTerms (0,0,0)) =
      (xs.map fun x => (ys.map fun y => proj (rectangleTerms source b.side b.den x y)).sum).sum := by
  have fold (ts : List (Int × Int × Int)) (a : Int × Int × Int) :
      proj (ts.foldl addTerms a) = proj a+(ts.map proj).sum := by
    induction ts generalizing a with
    | nil => simp
    | cons t rest ih =>
      simp only [List.foldl_cons,ih,hom,List.map_cons,List.sum_cons,add_assoc]
  dsimp only
  rw [fold,zero,zero_add,List.map_flatMap]
  simp only [List.map_map,Function.comp_def]
  generalize scaledSlices b.den b.xLo b.xHi = xs
  induction xs with
  | nil => rfl
  | cons a as ih => simp [List.sum_append,ih]

private theorem sampleComponent_correct (source : EndOfPotentialLine.Instance) (b : ScaledBox)
    (proj : Int × Int × Int → Int) (hom : ∀ a b, proj (addTerms a b) = proj a+proj b)
    (zero : proj (0,0,0) = 0) (factor : Nat) (f : Slice → Slice → Rat)
    (denPos : 0 < b.den) (xPos : b.xLo < b.xHi) (yPos : b.yLo < b.yHi)
    (term : ∀ a c : ScaledSlice,
      (proj (rectangleTerms source b.side b.den a c) : Rat)/(factor : Rat) =
        scaledVolume a c*f (a.toSlice b.den) (c.toSlice b.den)) :
    let xs := scaledSlices b.den b.xLo b.xHi
    let ys := scaledSlices b.den b.yLo b.yHi
    let total := (xs.flatMap fun x => ys.map fun y => rectangleTerms source b.side b.den x y).foldl addTerms (0,0,0)
    let volume := (b.xHi-b.xLo)*(b.yHi-b.yLo)
    (⟨proj total,volume*factor⟩ : Rational).toRat =
      rectangleAverage f (slices ((b.xLo : Rat)/b.den) ((b.xHi : Rat)/b.den))
        (slices ((b.yLo : Rat)/b.den) ((b.yHi : Rat)/b.den))
        (((b.xHi : Rat)/b.den-(b.xLo : Rat)/b.den)*((b.yHi : Rat)/b.den-(b.yLo : Rat)/b.den)) := by
  let den := (b.den : Rat)
  let xs := scaledSlices b.den b.xLo b.xHi
  let ys := scaledSlices b.den b.yLo b.yHi
  let volume := ((b.xHi : Rat)-(b.xLo : Rat))*((b.yHi : Rat)-(b.yLo : Rat))
  have denom : 0 < den := by dsimp only [den]; exact_mod_cast denPos
  have xCast : (b.xLo : Rat) < b.xHi := by exact_mod_cast xPos
  have yCast : (b.yLo : Rat) < b.yHi := by exact_mod_cast yPos
  have volumePos : 0 < volume := mul_pos (sub_pos.mpr xCast) (sub_pos.mpr yCast)
  have castSum (zs : List Int) : ((zs.sum : Int) : Rat) = (zs.map fun z : Int => (z : Rat)).sum := by
    induction zs with
    | nil => simp
    | cons z zs ih => simp [ih]
  let ints := fun x => ys.map (fun y => proj (rectangleTerms source b.side b.den x y))
  have sumEq :
      (((xs.map fun x => (ints x).sum).sum : Int) : Rat) =
        (xs.map fun x => (ys.map fun y => (proj (rectangleTerms source b.side b.den x y) : Rat)).sum).sum := by
    rw [castSum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    change ((ints x).sum : Rat) = _
    rw [castSum,List.map_map]
    rfl
  dsimp only
  rw [Rational.toRat_eq_div,sum_rectangleTerms source b proj hom zero,sumEq,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_sub xPos.le,Nat.cast_sub yPos.le]
  have numerators :
      (xs.map (fun x => (ys.map fun y => (proj (rectangleTerms source b.side b.den x y) : Rat)).sum)).sum/
        (factor : Rat) =
      (xs.map fun x => (ys.map fun y => scaledVolume x y*f (x.toSlice b.den) (y.toSlice b.den)).sum).sum := by
    simp only [div_eq_mul_inv,← List.sum_map_mul_right] at term ⊢
    simp only [term]
  have width (s : ScaledSlice) : (s.toSlice b.den).width = ((s.hi : Rat)-(s.lo : Rat))/den := by
    simp only [ScaledSlice.toSlice,Slice.width,den,sub_div]
  have scaledRow (a c : ScaledSlice) :
    (a.toSlice b.den).width*(c.toSlice b.den).width*f (a.toSlice b.den) (c.toSlice b.den) =
      scaledVolume a c*f (a.toSlice b.den) (c.toSlice b.den)/(den*den) := by
    rw [width,width]
    unfold scaledVolume
    ring
  have area :
      ((b.xHi : Rat)/b.den-(b.xLo : Rat)/b.den)*((b.yHi : Rat)/b.den-(b.yLo : Rat)/b.den) =
        volume/(den*den) := by
    unfold volume den
    ring
  rw [← scaledSlices_correct b.den b.xLo b.xHi denPos,
    ← scaledSlices_correct b.den b.yLo b.yHi denPos,area]
  unfold rectangleAverage
  simp only [List.map_map,Function.comp_def,scaledRow,div_eq_mul_inv,List.sum_map_mul_right]
  rw [← div_eq_mul_inv, show volume*(factor : Rat) = (factor : Rat)*volume by ring, ← div_div]
  rw [numerators]
  field_simp
  rfl

/-- The integer program returns the exact smoothed height and both
gradient components when its box is the averaging square. -/
theorem sampleBox_correct (source : EndOfPotentialLine.Instance) (b : ScaledBox)
    (denPos : 0 < b.den) (r x y : Rat) (pos : 0 < r) (small : 2*r ≤ 1)
    (left : (b.xLo : Rat)/b.den = x-r) (right : (b.xHi : Rat)/b.den = x+r)
    (bottom : (b.yLo : Rat)/b.den = y-r) (top : (b.yHi : Rat)/b.den = y+r)
    (xLo : 0 ≤ x-r) (xHi : x+r ≤ b.side) (yLo : 0 ≤ y-r) (yHi : y+r ≤ b.side) :
    let out := sampleBox (source,b)
    let sites := staircaseSites b.side ×ˢ staircaseSites b.side
    let height := heightSample b.side (staircasePicture source)
    out.height.toRat = smoothedHeight sites height r x y ∧
      (out.dx.toRat,out.dy.toRat) = smoothedGradient sites height r x y := by
  have den : (0 : Rat) < b.den := by exact_mod_cast denPos
  have widthPos (u v : Nat) (atLo : (u : Rat)/b.den < (v : Rat)/b.den) : u < v := by
    have lt := (div_lt_div_iff_of_pos_right den).mp atLo
    exact_mod_cast lt
  have xPos : b.xLo < b.xHi := by
    apply widthPos
    rw [left,right]
    linarith only [pos]
  have yPos : b.yLo < b.yHi := by
    apply widthPos
    rw [bottom,top]
    linarith only [pos]
  let h := heightSample b.side (staircasePicture source)
  let cell := fun (a c : Slice) => cellSamples h a.cell c.cell
  let value := fun (a c : Slice) => (cell a c).interpolate (a.midpoint-a.cell) (c.midpoint-c.cell)
  let dx := fun (a c : Slice) => (cell a c).slopeX (c.midpoint-c.cell)
  let dy := fun (a c : Slice) => (cell a c).slopeY (a.midpoint-a.cell)
  have heightLaw := sampleComponent_correct source b Prod.fst (fun _ _ => rfl) rfl
    ((2*b.den)*(2*b.den)) value denPos xPos yPos (fun a c => by
      have eq := (rectangleTerms_correct source b.side b.den a c denPos).1
      simpa only [value,cell,h,ScaledSlice.toSlice,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,pow_two] using eq)
  have xLaw := sampleComponent_correct source b (fun p => p.2.1) (fun _ _ => rfl) rfl
    (2*b.den) dx denPos xPos yPos (fun a c => by
      simpa only [dx,cell,h,ScaledSlice.toSlice,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using
        (rectangleTerms_correct source b.side b.den a c denPos).2.1)
  have yLaw := sampleComponent_correct source b (fun p => p.2.2) (fun _ _ => rfl) rfl
    (2*b.den) dy denPos xPos yPos (fun a c => by
      simpa only [dy,cell,h,ScaledSlice.toSlice,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat] using
        (rectangleTerms_correct source b.side b.den a c denPos).2.2)
  let out := sampleBox (source,b)
  let avg (f : Slice → Slice → Rat) :=
    rectangleAverage f (slices ((b.xLo : Rat)/b.den) ((b.xHi : Rat)/b.den))
      (slices ((b.yLo : Rat)/b.den) ((b.yHi : Rat)/b.den))
      (((b.xHi : Rat)/b.den-(b.xLo : Rat)/b.den)*((b.yHi : Rat)/b.den-(b.yLo : Rat)/b.den))
  have heightEq : out.height.toRat = avg value := by
    simpa only [out,sampleBox,Nat.mul_assoc,avg] using heightLaw
  have xEq : out.dx.toRat = avg dx := xLaw
  have yEq : out.dy.toRat = avg dy := yLaw
  dsimp only [avg] at heightEq xEq yEq
  rw [left,right,bottom,top,show x+r-(x-r) = 2*r by ring,show y+r-(y-r) = 2*r by ring]
    at heightEq xEq yEq
  change out.height.toRat = _ ∧ (out.dx.toRat,out.dy.toRat) = _
  rw [heightEq,xEq,yEq,smoothedHeight_eq_slice_average _ _ _ _ _ _ pos small,
    smoothedGradient_eq_slice_average _ _ _ _ _ _ pos small]
  have grid (v : Rat) (lo : 0 ≤ v-r) (hi : v+r ≤ b.side) (s : Slice) (member : s ∈ slices (v-r) (v+r)) :=
    (slices_in_interval _ _ (by linarith only [pos]) (by linarith only [small]) s member).cell_in_grid lo hi
  constructor
  · apply rectangleAverage_congr
    intro a ha c hc
    exact (sliceTensor_height b.side h a c (grid x xLo xHi a ha) (grid y yLo yHi c hc)).symm
  · apply Prod.ext <;> apply rectangleAverage_congr <;> intro a ha c hc
    · exact (congrArg Prod.fst (sliceTensor_gradient b.side h a c (grid x xLo xHi a ha) (grid y yLo yHi c hc))).symm
    · exact (congrArg Prod.snd (sliceTensor_gradient b.side h a c (grid x xLo xHi a ha) (grid y yLo yHi c hc))).symm

end TFNP.QuadraticKKT.StaircaseSmoothing
