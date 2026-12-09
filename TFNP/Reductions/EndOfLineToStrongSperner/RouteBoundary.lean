import TFNP.Reductions.EndOfLineToStrongSperner.CrossingTracks

/-! # The grid axes have no ports directed beyond the routed domain -/

namespace TFNP.PlanarPath

theorem crossingFlow_x_zero (x : EndOfLine.Instance) (y : Nat) :
    crossingFlow x ⟨0,y⟩ = none := by
  simp [crossingFlow,rawToward,Travel.move,Travel.flip]

theorem crossingFlow_y_zero (x : EndOfLine.Instance) (u : Nat) :
    crossingFlow x ⟨u,0⟩ = none := by
  simp [crossingFlow,rawToward,Travel.move,Travel.flip]

theorem routeHeading_left_in (x : EndOfLine.Instance) (y : Nat) : routeHeading (x,⟨0,y⟩,false) ≠ some .east := by
  intro chosen
  have left : (gridChart ⟨0,y⟩).1.x = 0 := by change 3*((0+1)/3) = 0; decide
  cases chart : gridChart ⟨0,y⟩ with
  | mk center offsets =>
    rw [chart] at left
    have zero : crossingFlow x center = none := by
      rcases center with ⟨u,v⟩
      obtain rfl : u = 0 := left
      exact crossingFlow_x_zero x v
    have candidate : rawHeading x ⟨0,y⟩ false = some .east := by
      simpa only [routeHeading,chart,zero] using chosen
    have signal := List.find?_some candidate
    simp [rawToward,Travel.move,Travel.flip] at signal

theorem routeHeading_left_out (x : EndOfLine.Instance) (y : Nat) : routeHeading (x,⟨0,y⟩,true) ≠ some .west := by
  intro chosen
  have left : (gridChart ⟨0,y⟩).1.x = 0 := by change 3*((0+1)/3) = 0; decide
  cases chart : gridChart ⟨0,y⟩ with
  | mk center offsets =>
    rw [chart] at left
    have zero : crossingFlow x center = none := by
      rcases center with ⟨u,v⟩
      obtain rfl : u = 0 := left
      exact crossingFlow_x_zero x v
    have candidate : rawHeading x ⟨0,y⟩ true = some .west := by
      simpa only [routeHeading,chart,zero] using chosen
    have signal := List.find?_some candidate
    simp [rawToward,Travel.move] at signal

theorem routeHeading_bottom_in (x : EndOfLine.Instance) (u : Nat) : routeHeading (x,⟨u,0⟩,false) ≠ some .north := by
  intro chosen
  have bottom : (gridChart ⟨u,0⟩).1.y = 0 := by change 3*((0+1)/3) = 0; decide
  cases chart : gridChart ⟨u,0⟩ with
  | mk center offsets =>
    rw [chart] at bottom
    have zero : crossingFlow x center = none := by
      rcases center with ⟨a,b⟩
      obtain rfl : b = 0 := bottom
      exact crossingFlow_y_zero x a
    have candidate : rawHeading x ⟨u,0⟩ false = some .north := by
      simpa only [routeHeading,chart,zero] using chosen
    have signal := List.find?_some candidate
    simp [rawToward,Travel.move,Travel.flip] at signal

theorem routeHeading_bottom_out (x : EndOfLine.Instance) (u : Nat) : routeHeading (x,⟨u,0⟩,true) ≠ some .south := by
  intro chosen
  have bottom : (gridChart ⟨u,0⟩).1.y = 0 := by change 3*((0+1)/3) = 0; decide
  cases chart : gridChart ⟨u,0⟩ with
  | mk center offsets =>
    rw [chart] at bottom
    have zero : crossingFlow x center = none := by
      rcases center with ⟨a,b⟩
      obtain rfl : b = 0 := bottom
      exact crossingFlow_y_zero x a
    have candidate : rawHeading x ⟨u,0⟩ true = some .south := by
      simpa only [routeHeading,chart,zero] using chosen
    have signal := List.find?_some candidate
    simp [rawToward,Travel.move] at signal

end TFNP.PlanarPath
