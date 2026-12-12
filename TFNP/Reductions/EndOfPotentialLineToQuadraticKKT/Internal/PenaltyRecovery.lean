import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaBackpropagation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleGridEstimates
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PenaltyParameters
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.Recovery

/-! # Recover an endpoint from any accepted point of a mesa penalty -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Backpropagation Mesa EndOfPotentialLine MeteredSubdivision

/-- The circuit's representation obligation. The intercepts may vary
with the gate perturbations, but are fixed over the entire input box.
The grid locations and gradients come from the deterministic oracle. -/
def RepresentsPerturbedMesa (ι : Type) [Fintype ι] [Nonempty ι]
    (o : MesaOracle) (gates : List AffineGate) (noise : Rat) : Prop :=
  ∀ gs : List (AffineGate × Rat), gs.map Prod.fst = gates →
    (∀ g ∈ gs, |g.2| ≤ noise) →
    ∃ intercept : GridAddress o.scale.intervals → ι → Face → Rat,
      (∀ i j face, |intercept i j face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤
        (meshSize o.scale.intervals)^2/8) ∧
      ∀ y : Nat → Rat, InBox (fun j => y j.val) →
        runClipped gs 2 y (gates.length+1) =
          1-(sampleVariantGrid o.scale.intervals (fun i => (o.gridSample i).gradient) intercept).envelope
            (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) (fun j => y j.val)

theorem recoverMesaPenalty_correct {ι : Type} [Fintype ι] [Nonempty ι]
    (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (gates : List AffineGate) (cap : Nat) (ready : CircuitReady 2 gates)
    (represents : RepresentsPerturbedMesa ι o gates (4*(penaltyParameters (cap,gates)).2.2.toRat))
    (answer : QuadraticKKT.Answer)
    (accepted : QuadraticKKT.IsSolution
      (buildQuadratic gates (penaltyParameters (cap,gates)).2.1 (penaltyParameters (cap,gates)).2.2) answer) :
    EndOfPotentialLine.IsSolution o.source (recoverQuadraticAnswer (o.source,answer)) := by
  let k := (penaltyParameters (cap,gates)).2.1
  let decay := (penaltyParameters (cap,gates)).2.2
  let g := buildQuadratic gates k decay
  obtain ⟨kDen,dDen,kPos,dPos,coeff,geom,small,scale,_⟩ := penaltyParameters_properties cap gates
  have gValid := buildQuadratic_valid gates k decay ready kDen dDen
  have gSize : g.linear.length = gates.length+2+2*gates.length := buildQuadratic_width gates k decay
  refine recoverQuadraticAnswer_correct o.source g gValid (by omega) ?_ answer accepted
  intro checked p isKKT
  let x := fun j => (RationalCircuit.read p j).toRat
  let point : Point := fun j => x j.val
  have valid : o.source.valid = true := by
    cases h : o.source.valid
    · simp [checkMeteredSource,h] at checked
    · rfl
  have ⟨_,pSize,coords,_⟩ := (QuadraticKKT.isSolution_point_iff g p).mp isKKT
  have inside : InBox point := by
    intro j
    have bounds := coords j.val (by have h := j.isLt; omega)
    exact ⟨bounds.2.1,bounds.2.2.1⟩
  have inset : (o.scale.inset point).1 =
      let side := staircaseSide o.source
      let r := 1/(smoothingRadiusDen side : Rat)
      r+((side : Rat)-2*r)*(RationalCircuit.read p 0).toRat := by
    unfold MesaScale.inset MesaScale.span MesaScale.radius
    rw [mesaScale_radiusDen,mesaScale_side]
    rfl
  dsimp only at inset ⊢
  rw [← inset]
  by_contra missing
  obtain ⟨axis,positive,i,room,close,gain⟩ := oracle_grid_ascent o width point inside valid checked missing
  let mesh := meshSize o.scale.intervals
  let steepness := 12*(o.scale.intervals : Rat)
  have nPos : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have steepnessPos : 0 < steepness := by dsimp only [steepness]; positivity
  have scaleEq : steepness*mesh = 12 := by unfold steepness mesh meshSize; field_simp
  have ⟨d,feasible,descent⟩ := envelope_uniform_descent gates (4*decay.toRat) mesh steepness x axis positive
    (oracle_mesh_bounds o).1 (oracle_mesh_bounds o).2 steepnessPos (by rw [scaleEq]; norm_num) inside room (by
      intro gs shape bounded
      obtain ⟨intercept,accuracy,value⟩ := represents gs shape bounded
      let grid := sampleVariantGrid o.scale.intervals (fun i => (o.gridSample i).gradient) intercept
      obtain ⟨j⟩ := ‹Nonempty ι›
      exact ⟨grid,(i,j),Finset.mem_univ _,oracle_grid_regular o width intercept accuracy,close,gain,value⟩)
  exact buildQuadratic_no_uniform_descent gates k decay ready kDen dDen kPos dPos coeff geom small scale
    p isKKT d feasible descent

end TFNP.QuadraticKKT.StaircaseSmoothing
