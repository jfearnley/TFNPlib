import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeHatBlock

/-! # Interpolate nine samples with two three-point stencils -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

structure StencilMatrix where
  first : StencilPins
  middle : StencilPins
  last : StencilPins

def StencilMatrix.Before (samples : StencilMatrix) (base : Nat) : Prop :=
  samples.first.Before base ∧ samples.middle.Before base ∧ samples.last.Before base

private theorem StencilPins.Before.mono {pins : StencilPins} {a b : Nat}
    (before : pins.Before a) (later : a ≤ b) : pins.Before b :=
  ⟨before.1.trans_le later,before.2.1.trans_le later,before.2.2.trans_le later⟩

def dotStencilGates (base : Nat) (weights samples : StencilPins) : List Gate :=
  [.mul weights.left samples.left,.mul weights.center samples.center,.mul weights.right samples.right,
    .add base (base+1),.add (base+3) (base+2)]

def dotStencilValue (values : Nat → ℚ) (weights samples : StencilPins) : ℚ :=
  values weights.left*values samples.left + values weights.center*values samples.center +
    values weights.right*values samples.right

private theorem dotStencilGates_valid (ports base : Nat) (weights samples : StencilPins)
    (weightReady : weights.Before base) (sampleReady : samples.Before base) :
    validGates ports base (dotStencilGates base weights samples) = true := by
  obtain ⟨wl,wm,wr⟩ := weightReady
  obtain ⟨sl,sm,sr⟩ := sampleReady
  simp only [dotStencilGates,validGates,Gate.ready,Bool.and_eq_true_iff,Bool.and_true,decide_eq_true_eq]
  omega

private theorem dotStencilGates_evaluated {ports values : Nat → ℚ} (base : Nat) (weights samples : StencilPins)
    (steps : Evaluated ports values base (dotStencilGates base weights samples)) :
    values (base+4) = dotStencilValue values weights samples := by
  have left : values base = values weights.left*values samples.left := steps 0 (by change 0 < 5; decide)
  have middle : values (base+1) = values weights.center*values samples.center := steps 1 (by change 1 < 5; decide)
  have right : values (base+2) = values weights.right*values samples.right := steps 2 (by change 2 < 5; decide)
  have pair : values (base+3) = values base+values (base+1) := steps 3 (by change 3 < 5; decide)
  have all : values (base+4) = values (base+3)+values (base+2) := steps 4 (by change 4 < 5; decide)
  rw [all,pair,left,middle,right]
  rfl

def interpolationGates (base : Nat) (horizontal vertical : StencilPins) (samples : StencilMatrix) : List Gate :=
  dotStencilGates base vertical samples.first ++
    (dotStencilGates (base+5) vertical samples.middle ++
      (dotStencilGates (base+10) vertical samples.last ++
        dotStencilGates (base+15) horizontal ⟨base+4,base+9,base+14⟩))

@[simp] theorem interpolationGates_length (base : Nat) (horizontal vertical : StencilPins) (samples : StencilMatrix) :
    (interpolationGates base horizontal vertical samples).length = 20 := rfl

theorem interpolationGates_valid (ports base : Nat) (horizontal vertical : StencilPins) (samples : StencilMatrix)
    (xReady : horizontal.Before base) (yReady : vertical.Before base) (ready : samples.Before base) :
    validGates ports base (interpolationGates base horizontal vertical samples) = true := by
  have first := dotStencilGates_valid ports base vertical samples.first yReady ready.1
  have middle := dotStencilGates_valid ports (base+5) vertical samples.middle (yReady.mono (by omega))
    (ready.2.1.mono (by omega))
  have last := dotStencilGates_valid ports (base+10) vertical samples.last (yReady.mono (by omega))
    (ready.2.2.mono (by omega))
  have final := dotStencilGates_valid ports (base+15) horizontal ⟨base+4,base+9,base+14⟩ (xReady.mono (by omega))
    (by change base+4 < base+15 ∧ base+9 < base+15 ∧ base+14 < base+15; omega)
  unfold interpolationGates
  rw [validGates_append,first]
  change (_ && validGates ports (base+5) _) = true
  rw [validGates_append,middle]
  change (_ && (_ && validGates ports (base+10) _)) = true
  rw [validGates_append,last]
  change (_ && (_ && (_ && validGates ports (base+15) _))) = true
  rw [final]
  rfl

def StencilMatrix.Reads (samples : StencilMatrix) (values : Nat → ℚ) (f : ℤ → ℤ → ℚ) (i j : ℤ) : Prop :=
  values samples.first.left = f (i-1) (j-1) ∧ values samples.first.center = f (i-1) j ∧
  values samples.first.right = f (i-1) (j+1) ∧ values samples.middle.left = f i (j-1) ∧
  values samples.middle.center = f i j ∧ values samples.middle.right = f i (j+1) ∧
  values samples.last.left = f (i+1) (j-1) ∧ values samples.last.center = f (i+1) j ∧
  values samples.last.right = f (i+1) (j+1)

def StencilPins.Hats (p : StencilPins) (values : Nat → ℚ) (coordinate : ℚ) (i : ℤ) : Prop :=
  values p.left = gridHat (coordinate-((i-1 : ℤ) : ℚ)) ∧
  values p.center = gridHat (coordinate-(i : ℚ)) ∧
  values p.right = gridHat (coordinate-((i+1 : ℤ) : ℚ))

theorem interpolationGates_evaluated {ports values : Nat → ℚ} (base : Nat)
    (horizontal vertical : StencilPins) (samples : StencilMatrix)
    (height : ℤ → ℤ → ℚ) (i j : ℤ) (x y : ℚ)
    (hx : horizontal.Hats values x i) (hy : vertical.Hats values y j) (read : samples.Reads values height i j)
    (steps : Evaluated ports values base (interpolationGates base horizontal vertical samples)) :
    values (base+19) = gridStencil₂ height i j x y := by
  unfold interpolationGates at steps
  obtain ⟨first,remainder⟩ := steps.append
  obtain ⟨middle,remainder⟩ := remainder.append
  obtain ⟨last,remainder⟩ := remainder.append
  have a := dotStencilGates_evaluated base vertical samples.first first
  have b := dotStencilGates_evaluated (base+5) vertical samples.middle middle
  have c := dotStencilGates_evaluated (base+10) vertical samples.last last
  have d := dotStencilGates_evaluated (base+15) horizontal ⟨base+4,base+9,base+14⟩ remainder
  obtain ⟨xl,xm,xr⟩ := hx
  obtain ⟨yl,ym,yr⟩ := hy
  obtain ⟨a1,a2,a3,b1,b2,b3,c1,c2,c3⟩ := read
  change values (base+19) = _ at d
  rw [d,dotStencilValue]
  change values horizontal.left*values (base+4)+values horizontal.center*values (base+9)+
    values horizontal.right*values (base+14) = _
  rw [a,b,c]
  simp only [dotStencilValue,xl,xm,xr,yl,ym,yr,a1,a2,a3,b1,b2,b3,c1,c2,c3,gridStencil₂,gridStencil]

end TFNP.MeteredSubdivision
