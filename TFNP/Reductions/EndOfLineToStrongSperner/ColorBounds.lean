import TFNP.Reductions.EndOfLineToStrongSperner.ColorCharts
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarBounds

/-! # Every painted interior chart lies strictly inside the outside faces -/

namespace TFNP.PlanarPath

private theorem rawPort_bounds (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool)
    (chosen : rawToward x p d outgoing = true) : 3*p.x+8 < planarSide x ∧ 3*p.y+8 < planarSide x := by
  obtain ⟨q,_,step⟩ := rawToward_selects x p d outgoing chosen
  cases outgoing
  · have bounds := scaledRawRoute_box x q p step
    exact ⟨bounds.2.1,bounds.2.2.2⟩
  · have bounds := scaledRawRoute_box x p q step
    exact ⟨bounds.1,bounds.2.2.1⟩

private theorem routePort_bounds (x : EndOfLine.Instance) (p : GridPoint) (d : Travel) (outgoing : Bool)
    (chosen : routeHeading (x,p,outgoing) = some d) : 3*p.x+5 < planarSide x ∧ 3*p.y+5 < planarSide x := by
  cases chart : crossingFlow x (gridChart p).1 with
  | none =>
    rw [routeHeading_regular x p outgoing chart] at chosen
    have seen := List.find?_some chosen
    have exactBounds := rawPort_bounds x p d outgoing seen
    omega
  | some flow =>
    have exactBounds := rawPort_bounds x (gridChart p).1 flow.horizontal true ((crossingFlow_tracks x _ flow chart).1 true)
    have coords := gridChart_coordinates p
    have offsets := gridChart_offsets p
    change (-1 : Int) ≤ (gridChart p).2.1 ∧ (gridChart p).2.1 ≤ 1 ∧
      -1 ≤ (gridChart p).2.2 ∧ (gridChart p).2.2 ≤ 1 at offsets
    omega

private theorem entrancePort_bounds (x : EndOfLine.Instance) (p : GridPoint) (d : Travel)
    (chosen : colorEntrance x p = some d) : 3*p.x+5 < planarSide x ∧ 3*p.y+5 < planarSide x := by
  by_cases center : p = base 0
  · subst p
    let n := vertexCount x
    change 5 < 20*(n+1)*(n+1) ∧ 5 < 20*(n+1)*(n+1)
    constructor <;> nlinarith
  · exact routePort_bounds x p d false ((colorEntrance_eq x p center).symm.trans chosen)

private theorem stencil_with_no_ports (a b : Int) : stencilColor ((none,none),a,b) = .negative := by
  simp [stencilColor]

theorem scaledColor_painted_bounds (x : EndOfLine.Instance) (p : GridPoint)
    (xLow : 2 ≤ p.x) (yLow : 2 ≤ p.y) (xHigh : p.x < planarSide x) (yHigh : p.y < planarSide x)
    (painted : scaledPathColor (x,p) ≠ .negative) : p.x+1 < planarSide x ∧ p.y+1 < planarSide x := by
  rw [scaledPathColor_chart x p xLow yLow xHigh yHigh] at painted
  let v := colorVertex p
  have bounds : 3*v.x+5 < planarSide x ∧ 3*v.y+5 < planarSide x := by
    cases enters : colorEntrance x v with
    | some d => exact entrancePort_bounds x v d enters
    | none =>
      cases leaves : routeHeading (x,v,true) with
      | some d => exact routePort_bounds x v d true leaves
      | none =>
        have empty : colorPorts x v = (none,none) := Prod.ext enters leaves
        change stencilColor (colorPorts x v,colorOffset p.x,colorOffset p.y) ≠ .negative at painted
        rw [empty,stencil_with_no_ports] at painted
        exact (painted rfl).elim
  have maxX : p.x ≤ 3*v.x+4 := by change p.x ≤ 3*((p.x+1)/3-1)+4; omega
  have maxY : p.y ≤ 3*v.y+4 := by change p.y ≤ 3*((p.y+1)/3-1)+4; omega
  omega

theorem scaledColor_outer_row (x : EndOfLine.Instance) (p : GridPoint)
    (xLow : 2 ≤ p.x) (yLow : 2 ≤ p.y) (xHigh : p.x < planarSide x) (yHigh : p.y < planarSide x)
    (outside : p.x+1 = planarSide x ∨ p.y+1 = planarSide x) : scaledPathColor (x,p) = .negative := by
  by_contra painted
  have inside := scaledColor_painted_bounds x p xLow yLow xHigh yHigh painted
  omega

end TFNP.PlanarPath
