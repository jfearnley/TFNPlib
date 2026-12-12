import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Construction
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.DisplacementSummary
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.ProgramRange
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RecoverCorrect

/-! # Recover a discrete Brouwer square from every accepted path equilibrium -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal

open Caterpillar GateGame Polymatrix RegisterProgram

theorem correct (g : DiscreteBrouwer2D.Instance) (profile : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (build g) profile) :
    DiscreteBrouwer2D.IsSolution g (recover (g, profile)) := by
  by_cases valid : g.valid = true
  · let p := program g
    let data := links p
    let state := layerState profile 0
    have bounded : InUnit state := layer_inUnit p profile solution 0 (Nat.zero_le _)
    have compiled := BrouwerProgram.compile_inRange (ThickGrid.axis g) (BrouwerProgram.netOf g)
    have follows := run_eq_of_layerEquations p state (layerState profile) rfl
      (fun j hj => layers_equations p profile solution compiled j hj)
    have xFixed : run p state 0 = state 0 :=
      (congrFun follows.symm 0).trans (feedback_equations p profile solution 0 (by decide)).symm
    have yFixed : run p state 1 = state 1 :=
      (congrFun follows.symm 1).trans (feedback_equations p profile solution 1 (by decide)).symm
    have tri := BrouwerProgram.colors_of_fixed g valid state bounded xFixed yFixed
    obtain ⟨_, mixed, _⟩ := (PathPolymatrixNash.isSolution_iff 400 (build g) profile).mp solution
    have xSpine := spineRaw_spec data profile mixed 1 (1 : Action)
    have ySpine := spineRaw_spec data profile mixed 1 (3 : Action)
    have inputX : state 0 = 10 * (spineRaw (profile,1,1)).toRat :=
      congrArg (fun x : Rat => 10*x) xSpine.2.symm
    have inputY : state 1 = 10 * (spineRaw (profile,1,3)).toRat :=
      congrArg (fun x : Rat => 10*x) ySpine.2.symm
    have xNonnegative : 0 ≤ (spineRaw (profile,1,1)).toRat := by linarith [(bounded 0).1, inputX]
    have yNonnegative : 0 ≤ (spineRaw (profile,1,3)).toRat := by linarith [(bounded 1).1, inputY]
    let side := 4 * ThickGrid.side g
    have hasSide : 1 ≤ side := by
      have pos : 0 < side := Nat.mul_pos (by decide) (ThickGrid.side_pos g)
      omega
    have xCell := firstSampleCell_eq side hasSide (spineRaw (profile,1,1)) xSpine.1 xNonnegative
    have yCell := firstSampleCell_eq side hasSide (spineRaw (profile,1,3)) ySpine.1 yNonnegative
    rw [← inputX] at xCell
    rw [← inputY] at yCell
    apply recover_of_tricolored g profile valid
    change DiscreteBrouwer2D.hasAllColors (ThickGrid.squareColors g
      (firstSampleCell side (spineRaw (profile, 1, 1))) (firstSampleCell side (spineRaw (profile, 1, 3)))) = true
    rw [xCell, yCell]
    exact tri
  · change DiscreteBrouwer2D.check (g, recover (g, profile)) = true
    cases h : g.valid <;> simp [recover, h, DiscreteBrouwer2D.check] at valid ⊢

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal
