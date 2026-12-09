import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSampleProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridLipschitz
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeMedian

/-! # Convert probe bits into grid addresses and recover exact interpolation -/

namespace TFNP.MeteredSubdivision

def fromProbeBits (bits : Bits) : Nat := bits.foldl LocalOpt.unsignedStep 0

private theorem fromProbeBits_accum (width word initial : Nat) (fits : word < 2^width) :
    (gridAddress width word).foldl LocalOpt.unsignedStep initial = initial*2^width+word := by
  induction width generalizing word initial with
  | zero =>
    have same : word = 0 := by simpa using fits
    simp [gridAddress,same]
  | succ width ih =>
    let cut := 2^width
    have next : word < 2*cut := by simpa only [cut,Nat.pow_succ,Nat.mul_comm] using fits
    by_cases high : cut ≤ word
    · have lower : word-cut < cut := by omega
      simp only [gridAddress,show 2^width ≤ word from high,↓reduceIte,List.foldl_cons,LocalOpt.unsignedStep,
        Nat.pow_succ]
      rw [ih _ _ lower]
      have joined : cut+(word-cut) = word := Nat.add_sub_of_le high
      change (2*initial+1)*cut+(word-cut) = initial*(cut*2)+word
      calc
        _ = initial*(cut*2)+(cut+(word-cut)) := by ring
        _ = _ := by rw [joined]
    · have lower : word < cut := Nat.lt_of_not_ge high
      simp only [gridAddress,show ¬2^width ≤ word from high,↓reduceIte,List.foldl_cons,LocalOpt.unsignedStep,
        Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.pow_succ]
      rw [ih _ _ lower]
      ring

theorem fromProbeBits_address (width word : Nat) (fits : word < 2^width) :
    fromProbeBits (gridAddress width word) = word := by
  simpa only [fromProbeBits,Nat.zero_mul,Nat.zero_add] using fromProbeBits_accum width word 0 fits

def staircaseProbeWidth (x : EndOfPotentialLine.Instance) : Nat :=
  x.line.successor.inputWidth+x.potential.outputWidth+7

def staircaseProbeAxes (x : EndOfPotentialLine.Instance) : List Unit :=
  let half := x.line.successor.inputs ++ x.potential.outputs.map (fun _ => ()) ++ [(),(),(),(),(),(),()]
  half ++ half

theorem staircaseProbeAxes_length (x : EndOfPotentialLine.Instance) :
    (staircaseProbeAxes x).length = 2*staircaseProbeWidth x := by
  simp [staircaseProbeAxes,staircaseProbeWidth,BooleanCircuit.inputWidth,BooleanCircuit.outputWidth]
  omega

def runStaircaseProbe (input : EndOfPotentialLine.Instance × Bits) : Bits :=
  let (x,wires) := input
  let n := staircaseProbeWidth x
  queryStencilColors (x,(fromProbeBits (wires.take n),fromProbeBits (wires.drop n)))

theorem runStaircaseProbe_length (input : EndOfPotentialLine.Instance × Bits) :
    (runStaircaseProbe input).length = 45 := by
  rcases input with ⟨x,wires⟩
  let a : ℤ := fromProbeBits (wires.take (staircaseProbeWidth x))
  let b : ℤ := fromProbeBits (wires.drop (staircaseProbeWidth x))
  change (queryStencilColors (x,(a,b))).length = 45
  exact queryStencilColors_length (x,(a,b))

theorem runStaircaseProbe_correct (x : EndOfPotentialLine.Instance) (a b : Nat)
    (fitsA : a < 2^staircaseProbeWidth x) (fitsB : b < 2^staircaseProbeWidth x) :
    runStaircaseProbe (x,gridAddress (staircaseProbeWidth x) a ++ gridAddress (staircaseProbeWidth x) b) =
      queryStencilColors (x,(a,b)) := by
  have length (width index : Nat) : (gridAddress width index).length = width := by
    induction width generalizing index with
    | zero => rfl
    | succ width ih =>
      by_cases top : 2^width ≤ index <;> simp only [gridAddress,top,↓reduceIte,List.length_cons,ih]
  unfold runStaircaseProbe
  dsimp only
  have left : (gridAddress (staircaseProbeWidth x) a).length = staircaseProbeWidth x := length ..
  rw [List.take_left' left,List.drop_left' left,fromProbeBits_address _ _ fitsA,fromProbeBits_address _ _ fitsB]

theorem staircaseProbeWidth_fits (x : EndOfPotentialLine.Instance) : staircaseSide x+1 < 2^staircaseProbeWidth x := by
  let power := 2^(x.line.successor.inputWidth+x.potential.outputWidth)
  have positive : 0 < power := Nat.two_pow_pos _
  have limit : staircaseAddressLimit x = 2*power := by
    simp only [staircaseAddressLimit,meteredStride,PlanarPath.vertexCount_eq,power,Nat.pow_add,Nat.mul_assoc]
  unfold staircaseSide staircaseProbeWidth
  rw [limit,Nat.pow_add]
  change 32*(2*power)+16+1 < power*128
  omega

theorem probeMedian_interpolation (samples : ℤ → ℤ → ℚ) (width : Nat) (px py : ℚ)
    (nonnegX : 0 ≤ px) (nonnegY : 0 ≤ py)
    (fitsX : (⌊px⌋ : ℤ).toNat+1 < 2^width) (fitsY : (⌊py⌋ : ℤ).toNat+1 < 2^width)
    (outputs : Fin 5 → ℚ)
    (stable : ∀ i : Fin 5, ∀ a b : Nat,
      softAddress probeMargin width (px+probeOffset i) = (gridAddress width a).map (fun bit => if bit then 1 else 0) →
      softAddress probeMargin width (py+probeOffset i) = (gridAddress width b).map (fun bit => if bit then 1 else 0) →
      outputs i = gridStencil₂ samples a b px py) :
    probeMedian outputs = cartesianGrid samples px py := by
  let a := ⌊px⌋
  let b := ⌊py⌋
  let x := px-(a : ℚ)
  let y := py-(b : ℚ)
  have a0 : 0 ≤ a := Int.le_floor.mpr nonnegX
  have b0 : 0 ≤ b := Int.le_floor.mpr nonnegY
  have x0 : 0 ≤ x := sub_nonneg.mpr (Int.floor_le px)
  have y0 : 0 ≤ y := sub_nonneg.mpr (Int.floor_le py)
  have x1 : x < 1 := by have h := Int.lt_floor_add_one px; dsimp only [x,a]; linarith
  have y1 : y < 1 := by have h := Int.lt_floor_add_one py; dsimp only [y,b]; linarith
  have restoreX : (a : ℚ)+x = px := by dsimp only [x]; ring
  have restoreY : (b : ℚ)+y = py := by dsimp only [y]; ring
  apply probeMedian_recovers x y x1 y1 outputs
  intro i safeX safeY
  have digitsX := probeAddress_exact width a.toNat x i x0 fitsX safeX
  have digitsY := probeAddress_exact width b.toNat y i y0 fitsY safeY
  have natX : (a.toNat : ℚ) = (a : ℚ) := by exact_mod_cast Int.toNat_of_nonneg a0
  have natY : (b.toNat : ℚ) = (b : ℚ) := by exact_mod_cast Int.toNat_of_nonneg b0
  rw [natX,restoreX] at digitsX
  rw [natY,restoreY] at digitsY
  rw [stable i _ _ digitsX digitsY,Nat.cast_add,Nat.cast_add,Int.toNat_of_nonneg a0,Int.toNat_of_nonneg b0,← restoreX,← restoreY,
    gridStencil₂_exact samples a b x y (probeCarry x i) (probeCarry y i) x0 x1.le y0 y1.le
      (by unfold probeCarry; split <;> omega) (by unfold probeCarry; split <;> omega),
    cartesianGrid_on samples a b x y x0 x1.le y0 y1.le]
  rfl

end TFNP.MeteredSubdivision
