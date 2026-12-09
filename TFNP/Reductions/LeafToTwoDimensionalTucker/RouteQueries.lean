import TFNP.Reductions.LeafToTwoDimensionalTucker.EdgeLayout

/-! # Local queries to the tile centerlines -/

namespace TFNP.LeafToTwoDimensionalTucker

open PTime.Encoding
open LocalOpt (unsigned)

def routesAtPort (x : Leaf.Instance) (vertex : Bits) (port : Port) : List (List TilePoint) :=
  match portNeighbor x vertex port with
  | none => []
  | some other =>
    let reverse := portFor x other vertex
    let count := 2 ^ x.first.inputWidth
    let v := unsigned vertex
    let w := unsigned other
    if v < w then edgeRoutes count v w port reverse else edgeRoutes count w v reverse port

theorem routesAtPort_reciprocal {x : Leaf.Instance} {v w : Bits} {port reverse : Port}
    (first : portNeighbor x v port = some w) (second : portNeighbor x w reverse = some v)
    (width : v.length = w.length) : routesAtPort x v port = routesAtPort x w reverse := by
  have edge := (portNeighbor_mem_iff x v w).mp (by cases port <;> simp_all)
  have distinct : v ≠ w := by
    simp only [Leaf.Instance.adjacent, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at edge
    exact edge.1.1
  have numeric : unsigned v ≠ unsigned w := fun same => distinct (LocalOpt.unsigned_injective_of_length_eq width same)
  have selectFirst := portFor_unique x v w port first
  have selectSecond := portFor_unique x w v reverse second
  rcases numeric.lt_or_gt with less | greater
  · simp [routesAtPort, first, second, selectFirst, selectSecond, less, Nat.not_lt_of_gt less]
  · simp [routesAtPort, first, second, selectFirst, selectSecond, greater, Nat.not_lt_of_gt greater]

/-- A forward crossing from column `column` to column `column+1` in `row`. -/
def crossesEast (column row : Nat) (segment : TilePoint × TilePoint) : Bool :=
  segment.1.2 == row && segment.2.2 == row && segment.1.1 ≤ column && column < segment.2.1

/-- A forward crossing from row `row` to row `row+1` in `column`. -/
def crossesSouth (column row : Nat) (segment : TilePoint × TilePoint) : Bool :=
  segment.1.1 == column && segment.2.1 == column && segment.1.2 ≤ row && row < segment.2.2

def reverseSegment (segment : TilePoint × TilePoint) : TilePoint × TilePoint := (segment.2, segment.1)

def crossesWest (column row : Nat) (segment : TilePoint × TilePoint) : Bool :=
  crossesEast column row (reverseSegment segment)

def crossesNorth (column row : Nat) (segment : TilePoint × TilePoint) : Bool :=
  crossesSouth column row (reverseSegment segment)

def crosses (routes : List (List TilePoint)) (test : (TilePoint × TilePoint) → Bool) : Bool :=
  routes.any fun route => (route.zip route.tail).any test

theorem crosses_iff {routes : List (List TilePoint)} {test : (TilePoint × TilePoint) → Bool} :
    crosses routes test = true ↔ ∃ route ∈ routes, ∃ segment ∈ route.zip route.tail, test segment = true := by
  simp [crosses, List.any_eq_true]

theorem crossesEast_iff (column row : Nat) (u v : TilePoint) : crossesEast column row (u,v) = true ↔
    u.2 = row ∧ v.2 = row ∧ u.1 ≤ column ∧ column < v.1 := by
  simp only [crossesEast, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  tauto

theorem crossesSouth_iff (column row : Nat) (u v : TilePoint) : crossesSouth column row (u,v) = true ↔
    u.1 = column ∧ v.1 = column ∧ u.2 ≤ row ∧ row < v.2 := by
  simp only [crossesSouth, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  tauto

theorem edgeRoutes_boundary {n lo hi : Nat} (ordered : lo < hi) (inside : hi < n)
    (a b : Port) (row : Nat) (onGrid : row < tileCount n) :
    let routes := edgeRoutes n lo hi a b
    let last := tileCount n - 1
    (crosses routes (crossesEast (last-1) row) = crosses routes (crossesWest 0 (last-row))) ∧
    (crosses routes (crossesWest (last-1) row) = crosses routes (crossesEast 0 (last-row))) ∧
    (crosses routes (crossesEast (last-1) row) && crosses routes (crossesWest (last-1) row)) = false := by
  have loFits := ordered.trans inside
  have width : 3 < tileCount n := by unfold tileCount; omega
  have colBefore : portColumn lo a ≤ tileCount n - 1 - 1 := by
    have := (portColumn_interior (by omega : 1 < n) loFits a).2
    omega
  have colAfter : 1 < portColumn lo a := (portColumn_interior (by omega : 1 < n) loFits a).1
  have rowBound := portRow_lt loFits a
  have reflect : (tileCount n-1-row = reflectedRow n lo a) ↔ row = portRow lo a := by
    unfold reflectedRow tileCount at *
    omega
  have reflect' : (reflectedRow n lo a = tileCount n-1-row) ↔ portRow lo a = row := by
    rw [eq_comm, reflect, eq_comm]
  have widthL : 1 ≤ tileCount n - 1 - 1 := by omega
  have widthR : tileCount n-1-1 < tileCount n-1 := by omega
  have notRight : ¬tileCount n-1 ≤ tileCount n-1-1 := by omega
  have notColumn : ¬portColumn lo a ≤ 0 := by omega
  cases a <;> cases b <;>
    simp [edgeRoutes, crosses, crossesEast, crossesWest, reverseSegment, List.zip, vertexTile, rightTile, leftTile,
      colBefore, widthL, widthR, notRight, notColumn] <;> grind

def Port.isOutbound : Port → Bool
  | .outbound => true
  | .inbound => false

theorem edgeRoutes_ports {n lo hi : Nat} (ordered : lo < hi) (inside : hi < n) (a b : Port) :
    let routes := edgeRoutes n lo hi a b
    (crosses routes (crossesEast 1 (portRow lo a)) = a.isOutbound) ∧
    (crosses routes (crossesWest 1 (portRow lo a)) = !a.isOutbound) ∧
    (crosses routes (crossesEast 1 (portRow hi b)) = b.isOutbound) ∧
    (crosses routes (crossesWest 1 (portRow hi b)) = !b.isOutbound) := by
  have loFits := ordered.trans inside
  have column : 1 < portColumn lo a := (portColumn_interior (by omega : 1 < n) loFits a).1
  have right : 1 < tileCount n - 1 := by unfold tileCount; omega
  have rows : portRow lo a ≠ portRow hi b := fun same => ordered.ne (portRow_injective same).1
  have loOrd := reflectedRow_disjoint loFits loFits a a
  have hiOrd := reflectedRow_disjoint inside loFits b a
  cases a <;> cases b <;>
    simp [edgeRoutes, crosses, crossesEast, crossesWest, reverseSegment, List.zip, vertexTile, rightTile, leftTile,
      Port.isOutbound, column, rows, rows.symm, loOrd.ne.symm, hiOrd.ne.symm, right]

end TFNP.LeafToTwoDimensionalTucker
