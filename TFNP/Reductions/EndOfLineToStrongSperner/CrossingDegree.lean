import TFNP.Reductions.EndOfLineToStrongSperner.SeamHeadings

/-! # Crossing replacements introduce no source or sink -/

namespace TFNP.PlanarPath

private theorem crossingArm_active (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow) (a : Arm)
    (found : crossingFlow x center = some flow) :
    let p := portPosition center (.arm a)
    (routeHeading (x,p,false)).isSome = true ∧ (routeHeading (x,p,true)).isSome = true := by
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x center flow found
  have external := crossingArm_external_heading x center flow a found
  dsimp only at external ⊢
  cases side : flow.isExit a
  · have advanced : advance flow (.arm a) = some (armCorner flow a) := by simp [advance,side]
    have internal := (crossing_internal_heading x center flow (.arm a) (armCorner flow a) px py hx hy found advanced).1
    rw [side] at external
    exact ⟨by rw [external]; rfl,by rw [internal]; rfl⟩
  · have retreated : retreat flow (.arm a) = some (armCorner flow a) := by simp [retreat,side]
    have advanced := (advance_retreat flow (armCorner flow a) (.arm a)).mpr retreated
    have internal := (crossing_internal_heading x center flow (armCorner flow a) (.arm a) px py hx hy found advanced).2
    rw [side] at external
    exact ⟨by rw [internal]; rfl,by rw [external]; rfl⟩

private theorem crossingCorner_balanced (x : EndOfLine.Instance) (center : GridPoint) (flow : Flow)
    (a b : Bool) (found : crossingFlow x center = some flow) :
    let p := portPosition center (.corner a b)
    (routeHeading (x,p,false)).isSome = (routeHeading (x,p,true)).isSome := by
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  obtain ⟨hx,hy⟩ := crossingFlow_aligned x center flow found
  let port := CrossingPoint.corner a b
  have chart := gridChart_port center port px py hx hy
  have origin : ((portDelta port).1 == 0 && (portDelta port).2 == 0) = false := by cases a <;> cases b <;> decide
  have chosen := crossingPort_delta port
  change (routeHeading (x,portPosition center port,false)).isSome = (routeHeading (x,portPosition center port,true)).isSome
  simp only [routeHeading,chart,found,crossHeading,origin,Bool.false_eq_true,↓reduceIte,chosen]
  have available : (retreat flow port).isSome = (advance flow port).isSome := by
    rcases flow with ⟨h,v⟩
    cases h <;> cases v <;> cases a <;> cases b <;> decide
  cases first : retreat flow port <;> cases second : advance flow port <;>
    simp [first,second] at available
  all_goals rfl

theorem crossingPort_offsets (u v : Int) (hx : -1 ≤ u ∧ u ≤ 1) (hy : -1 ≤ v ∧ v ≤ 1)
    (nonzero : ¬(u = 0 ∧ v = 0)) : portDelta (crossingPort u v) = (u,v) := by
  have uCases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
  have vCases : v = -1 ∨ v = 0 ∨ v = 1 := by omega
  rcases uCases with rfl | rfl | rfl <;> rcases vCases with rfl | rfl | rfl <;>
    first | decide | exact (nonzero ⟨rfl,rfl⟩).elim

theorem crossingChart_balanced (x : EndOfLine.Instance) (p : GridPoint) (flow : Flow)
    (found : crossingFlow x (gridChart p).1 = some flow) :
    (routeHeading (x,p,false)).isSome = (routeHeading (x,p,true)).isSome := by
  let center := (gridChart p).1
  let u := (gridChart p).2.1
  let v := (gridChart p).2.2
  have chart : gridChart p = (center,u,v) := rfl
  change crossingFlow x center = some flow at found
  obtain ⟨px,py⟩ := crossing_has_room x center flow found
  by_cases onCenter : u = 0 ∧ v = 0
  · simp [routeHeading,chart,found,crossHeading,onCenter.1,onCenter.2]
  · have inside := gridChart_offsets p
    change (-1 : Int) ≤ u ∧ u ≤ 1 ∧ -1 ≤ v ∧ v ≤ 1 at inside
    let port := crossingPort u v
    have delta : (gridChart p).2 = portDelta port :=
      (crossingPort_offsets u v ⟨inside.1,inside.2.1⟩ inside.2.2 onCenter).symm
    have atPort : p = portPosition center port := chart_port_position p port px py delta
    rw [atPort]
    cases kind : port with
    | arm a =>
      obtain ⟨arrives,leaves⟩ := crossingArm_active x center flow a found
      rw [arrives,leaves]
    | corner a b => exact crossingCorner_balanced x center flow a b found

end TFNP.PlanarPath
