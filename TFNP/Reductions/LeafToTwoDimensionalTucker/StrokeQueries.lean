import TFNP.Reductions.LeafToTwoDimensionalTucker.LaneProfiles

/-! # Directed intervals in the routing lanes -/

namespace TFNP.LeafToTwoDimensionalTucker

/-- A directed straight stroke, including its two terminal tile centers. -/
structure Stroke where
  start : Nat
  finish : Nat
  deriving DecidableEq, Repr

def Stroke.forward (s : Stroke) (seam : Nat) : Bool :=
  s.start ≤ seam && seam < s.finish

def Stroke.backward (s : Stroke) (seam : Nat) : Bool :=
  s.finish ≤ seam && seam < s.start

def edgeRowStroke (n lo hi : Nat) (a b : Port) (row : Nat) : Option Stroke :=
  let lane := portColumn lo a
  let endAtLo := if a = b then tileCount n - 1 else lane
  if portRow lo a == row then
    some (if a.isOutbound then ⟨1, endAtLo⟩ else ⟨endAtLo, 1⟩)
  else if portRow hi b == row then
    some (if b.isOutbound then ⟨1, lane⟩ else ⟨lane, 1⟩)
  else if decide (a = b) && reflectedRow n lo a == row then
    some (if a.isOutbound then ⟨lane, 0⟩ else ⟨0, lane⟩)
  else none

def edgeColumnStroke (n lo hi : Nat) (a b : Port) (column : Nat) : Option Stroke :=
  let upper := if a = b then reflectedRow n lo a else portRow lo a
  if portColumn lo a == column then
    some (if b.isOutbound then ⟨portRow hi b, upper⟩ else ⟨upper, portRow hi b⟩)
  else none

def isolatedRowStroke (v row : Nat) : Option Stroke :=
  let lane := portColumn v .outbound
  if portRow v .outbound == row then some ⟨1, lane⟩
  else if portRow v .inbound == row then some ⟨lane, 1⟩
  else none

def isolatedColumnStroke (v column : Nat) : Option Stroke :=
  if portColumn v .outbound == column then some ⟨portRow v .outbound, portRow v .inbound⟩ else none

theorem edgeRowStroke_spec {n lo hi : Nat} (ordered : lo < hi) (inside : hi < n)
    (a b : Port) (column row : Nat) :
    let routes := edgeRoutes n lo hi a b
    let stroke := edgeRowStroke n lo hi a b row
    crosses routes (crossesEast column row) = stroke.any (·.forward column) ∧
    crosses routes (crossesWest column row) = stroke.any (·.backward column) := by
  have loFits := ordered.trans inside
  have distinct : portRow lo a ≠ portRow hi b := fun eq => ordered.ne (portRow_injective eq).1
  have loOrd := reflectedRow_disjoint loFits loFits a a
  have hiOrd := reflectedRow_disjoint inside loFits b a
  by_cases atLo : portRow lo a = row <;> by_cases atHi : portRow hi b = row <;>
    by_cases reflected : reflectedRow n lo a = row <;> cases a <;> cases b <;>
    simp_all [edgeRoutes, edgeRowStroke, crosses, crossesEast, crossesWest, reverseSegment, vertexTile,
      leftTile, rightTile, Port.isOutbound, Stroke.forward, Stroke.backward, List.zip] <;> grind

theorem edgeColumnStroke_spec (n lo hi : Nat) (a b : Port) (column row : Nat) :
    let routes := edgeRoutes n lo hi a b
    let stroke := edgeColumnStroke n lo hi a b column
    crosses routes (crossesSouth column row) = stroke.any (·.forward row) ∧
    crosses routes (crossesNorth column row) = stroke.any (·.backward row) := by
  by_cases lane : portColumn lo a = column <;> cases a <;> cases b <;>
    simp_all [edgeRoutes, edgeColumnStroke, crosses, crossesSouth, crossesNorth, reverseSegment, vertexTile,
      leftTile, rightTile, Port.isOutbound, Stroke.forward, Stroke.backward, List.zip] <;> grind

theorem isolatedRowStroke_spec (v column row : Nat) :
    let routes := isolatedRoutes v
    let stroke := isolatedRowStroke v row
    crosses routes (crossesEast column row) = stroke.any (·.forward column) ∧
    crosses routes (crossesWest column row) = stroke.any (·.backward column) := by
  by_cases out : portRow v .outbound = row <;> by_cases inc : portRow v .inbound = row <;>
    simp_all [isolatedRoutes, isolatedRowStroke, crosses, crossesEast, crossesWest, reverseSegment,
      vertexTile, Stroke.forward, Stroke.backward, List.zip, portRow] <;> grind

theorem isolatedColumnStroke_spec (v column row : Nat) :
    let routes := isolatedRoutes v
    let stroke := isolatedColumnStroke v column
    crosses routes (crossesSouth column row) = stroke.any (·.forward row) ∧
    crosses routes (crossesNorth column row) = stroke.any (·.backward row) := by
  by_cases lane : portColumn v .outbound = column <;>
    simp_all [isolatedRoutes, isolatedColumnStroke, crosses, crossesSouth, crossesNorth, reverseSegment,
      vertexTile, Stroke.forward, Stroke.backward, List.zip]
  grind

end TFNP.LeafToTwoDimensionalTucker
