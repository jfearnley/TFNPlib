import TFNP.Reductions.LeafToTwoDimensionalTucker.VertexPorts

/-!
# Tile routes between the ports of a Leaf edge

Each port has an ordinary row, a reflected row, and a private column. An edge
uses the column of its smaller endpoint's port. Two ports of the same kind are
joined through the antipodal sides of the grid. This is the centerline geometry
of the tiling in Aisenberg, Bonet and Buss, Section 2 of
[2-D Tucker is PPA complete](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TuckerPPA/).
-/

namespace TFNP.LeafToTwoDimensionalTucker

abbrev TilePoint := Nat × Nat

def tileCount (vertices : Nat) : Nat := 4 * vertices + 2

def portRow (vertex : Nat) (port : Port) : Nat :=
  1 + 2 * vertex + match port with | .outbound => 0 | .inbound => 1

def reflectedRow (vertices vertex : Nat) (port : Port) : Nat :=
  tileCount vertices - 1 - portRow vertex port

def portColumn (vertex : Nat) (port : Port) : Nat := 2 + portRow vertex port

def vertexTile (vertex : Nat) (port : Port) : TilePoint := (1, portRow vertex port)

def leftTile (vertices vertex : Nat) (port : Port) : TilePoint := (0, reflectedRow vertices vertex port)

def rightTile (vertices vertex : Nat) (port : Port) : TilePoint := (tileCount vertices - 1, portRow vertex port)

theorem portRow_injective {v w : Nat} {a b : Port} (same : portRow v a = portRow w b) : v = w ∧ a = b := by
  cases a <;> cases b <;> simp [portRow] at same ⊢ <;> omega

theorem portRow_lt {n v : Nat} (fits : v < n) (port : Port) : portRow v port < 2*n+1 := by
  cases port <;> simp only [portRow] <;> omega

theorem portColumn_interior {n v : Nat} (positive : 1 < n) (fits : v < n) (port : Port) :
    1 < portColumn v port ∧ portColumn v port < tileCount n - 1 := by
  have index := portRow_lt fits port
  unfold portColumn tileCount
  omega

theorem leftTile_antipodal_right (n v : Nat) (port : Port) :
    leftTile n v port = (tileCount n - 1 - (rightTile n v port).1,
      tileCount n - 1 - (rightTile n v port).2) := by
  simp [leftTile, rightTile, reflectedRow]

theorem reflectedRow_disjoint {n v w : Nat} (vFits : v < n) (wFits : w < n) (p q : Port) :
    portRow v p < reflectedRow n w q := by
  have a := portRow_lt vFits p
  have b := portRow_lt wFits q
  unfold reflectedRow tileCount
  omega

private def decodePort (address : Nat) : Nat × Port :=
  (address / 2, if address % 2 == 0 then .outbound else .inbound)

private theorem decodePort_portRow (v : Nat) (port : Port) : decodePort (portRow v port - 1) = (v, port) := by
  have divEven : (2 * v) / 2 = v := by omega
  have divOdd : (2 * v + 1) / 2 = v := by omega
  have even : (2 * v) % 2 = 0 := by omega
  have odd : (2 * v + 1) % 2 = 1 := by omega
  cases port
  · have eq : portRow v .outbound - 1 = 2*v := by simp [portRow]
    simp [decodePort, eq, divEven, even]
  · have eq : portRow v .inbound - 1 = 2*v+1 := by simp [portRow]; omega
    simp [decodePort, eq, divOdd, odd]

/-- Decode a row into its vertex and port, recording whether the row is reflected. -/
def rowOwner (vertices row : Nat) : Bool × Nat × Port :=
  if row < 2 * vertices + 1 then (false, decodePort (row - 1))
  else (true, decodePort (tileCount vertices - 1 - row - 1))

/-- The columns reserved for vertical lanes are the only columns with a port owner. -/
def columnOwner (vertices column : Nat) : Option (Nat × Port) :=
  if 3 ≤ column && column < 3 + 2 * vertices then some (decodePort (column - 3)) else none

theorem rowOwner_portRow {n v : Nat} (fits : v < n) (port : Port) :
    rowOwner n (portRow v port) = (false, v, port) := by
  simp [rowOwner, portRow_lt fits port, decodePort_portRow]

theorem rowOwner_reflectedRow {n v : Nat} (fits : v < n) (port : Port) :
    rowOwner n (reflectedRow n v port) = (true, v, port) := by
  have ord := portRow_lt fits port
  have lower : ¬reflectedRow n v port < 2 * n + 1 := by unfold reflectedRow tileCount; omega
  have reflect : tileCount n - 1 - reflectedRow n v port = portRow v port := by
    unfold reflectedRow tileCount
    omega
  simp [rowOwner, lower, reflect, decodePort_portRow]

theorem rowOwner_antipodal (n row : Nat) (inside : row < tileCount n) :
    (rowOwner n (tileCount n-1-row)).2 = (rowOwner n row).2 := by
  have reflect : tileCount n-1-(tileCount n-1-row) = row := by omega
  by_cases ordinary : row < 2*n+1
  · have other : ¬tileCount n-1-row < 2*n+1 := by unfold tileCount; omega
    simp [rowOwner, ordinary, other, reflect]
  · have other : tileCount n-1-row < 2*n+1 := by unfold tileCount; omega
    simp [rowOwner, ordinary, other]

theorem rowOwner_vertex_lt (n row : Nat) (vertices : 0 < n) :
    (rowOwner n row).2.1 < n := by
  by_cases ordinary : row < 2*n+1
  · simp only [rowOwner, ordinary, ↓reduceIte, decodePort]
    omega
  · have low : 2*n+1 ≤ row := Nat.le_of_not_gt ordinary
    simp only [rowOwner, ordinary, ↓reduceIte, decodePort, tileCount]
    omega

theorem rowOwner_is_ordinary {n row : Nat} (ordinary : row < 2*n+1) : (rowOwner n row).1 = false := by
  simp [rowOwner, ordinary]

theorem rowOwner_is_reflected {n row : Nat} (reflected : 2*n+1 ≤ row) : (rowOwner n row).1 = true := by
  simp [rowOwner, Nat.not_lt_of_ge reflected]

theorem portRow_rowOwner {n row : Nat} (positive : 0 < row) (ordinary : row < 2*n+1) :
    portRow (rowOwner n row).2.1 (rowOwner n row).2.2 = row := by
  by_cases even : (row - 1) % 2 = 0 <;> simp [rowOwner, ordinary, decodePort, even, portRow] <;> omega

theorem columnOwner_portColumn {n v : Nat} (fits : v < n) (port : Port) :
    columnOwner n (portColumn v port) = some (v, port) := by
  have above : 3 ≤ portColumn v port := by cases port <;> simp [portColumn, portRow] <;> omega
  have below : portColumn v port < 3 + 2 * n := by have := portRow_lt fits port; unfold portColumn; omega
  have column : portColumn v port - 3 = portRow v port - 1 := by unfold portColumn; omega
  simp [columnOwner, above, below, column, decodePort_portRow]

/-- Directed centerlines for the edge with smaller vertex `lo` and larger vertex `hi`. -/
def edgeRoutes (vertices lo hi : Nat) (loPort hiPort : Port) : List (List TilePoint) :=
  let a := vertexTile lo loPort
  let b := vertexTile hi hiPort
  let col := portColumn lo loPort
  let atA : TilePoint := (col, a.2)
  let atB : TilePoint := (col, b.2)
  let reflected : TilePoint := (col, reflectedRow vertices lo loPort)
  match loPort, hiPort with
  | .outbound, .inbound => [[a, atA, atB, b]]
  | .inbound, .outbound => [[b, atB, atA, a]]
  | .outbound, .outbound => [[a, rightTile vertices lo loPort], [b, atB, reflected, leftTile vertices lo loPort]]
  | .inbound, .inbound => [[rightTile vertices lo loPort, a], [leftTile vertices lo loPort, reflected, atB, b]]

theorem edgeRoutes_axisAligned (n lo hi : Nat) (loPort hiPort : Port) :
    ∀ route ∈ edgeRoutes n lo hi loPort hiPort,
      route.IsChain (fun a b => a.1 = b.1 ∨ a.2 = b.2) := by
  cases loPort <;> cases hiPort <;>
    simp [edgeRoutes, List.isChain_cons, vertexTile, leftTile, rightTile]

theorem edgeRoutes_tile_bounds {n lo hi : Nat} (ordered : lo < hi) (inside : hi < n) (a b : Port) :
    ∀ route ∈ edgeRoutes n lo hi a b, ∀ point ∈ route, point.1 < tileCount n ∧ point.2 < tileCount n := by
  have positive : 1 < n := by omega
  have loFits : lo < n := ordered.trans inside
  have col := (portColumn_interior positive loFits a).2
  have loRow := portRow_lt loFits a
  have hiRow := portRow_lt inside b
  have count : 0 < tileCount n := by unfold tileCount; omega
  have one : 1 < tileCount n := by unfold tileCount; omega
  have rowA : portRow lo a < tileCount n := by unfold tileCount; omega
  have rowB : portRow hi b < tileCount n := by unfold tileCount; omega
  have edge : tileCount n - 1 < tileCount n := by omega
  have lane : portColumn lo a < tileCount n := by omega
  have reflected : reflectedRow n lo a < tileCount n := by unfold reflectedRow; omega
  cases a <;> cases b <;> simp [edgeRoutes, vertexTile, leftTile, rightTile] <;> grind

end TFNP.LeafToTwoDimensionalTucker
