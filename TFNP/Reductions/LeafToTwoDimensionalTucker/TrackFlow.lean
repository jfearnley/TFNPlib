import TFNP.Reductions.LeafToTwoDimensionalTucker.Tracks

/-!
# Conservation of directed wires inside the routing region

A straight stroke contributes one unit of net outgoing flow at its starting
tile center, and one unit of net incoming flow at its finishing tile center.
The endpoints of the horizontal and vertical pieces cancel at an ordinary
tile. The row and column queries agree about the route at a turn.
-/

namespace TFNP.LeafToTwoDimensionalTucker

def wireCount (present : Bool) : Int := if present then 1 else 0

def strokeFlux (stroke : Option Stroke) (axis : Nat) : Int :=
  wireCount (stroke.any (·.forward axis)) - wireCount (stroke.any (·.backward axis)) -
    wireCount (stroke.any (·.forward (axis-1))) + wireCount (stroke.any (·.backward (axis-1)))

@[simp] theorem strokeFlux_none (axis : Nat) : strokeFlux none axis = 0 := rfl

theorem strokeFlux_some (s : Stroke) {axis : Nat} (positive : 0 < axis) :
    strokeFlux (some s) axis = (if s.start = axis then 1 else 0) - (if s.finish = axis then 1 else 0) := by
  obtain ⟨start, finish⟩ := s
  simp only [strokeFlux, wireCount, Option.any, Stroke.forward, Stroke.backward, Bool.and_eq_true,
    decide_eq_true_eq]
  split_ifs <;> omega

private theorem isolated_flux {n v column row : Nat} (fits : v < n) (positive : 0 < column)
    (rowPositive : 0 < row) (interior : 1 < column ∨ 2*n+1 ≤ row) :
    strokeFlux (isolatedRowStroke v row) column + strokeFlux (isolatedColumnStroke v column) row = 0 := by
  have first := portRow_lt fits .outbound
  have second := portRow_lt fits .inbound
  by_cases out : portRow v .outbound = row <;> by_cases inc : portRow v .inbound = row <;>
    by_cases lane : portColumn v .outbound = column <;>
    simp_all [isolatedRowStroke, isolatedColumnStroke, strokeFlux_some] <;>
    (try split_ifs) <;> simp_all [portRow] <;> omega

private theorem edge_flux {n lo hi column row : Nat} (ordered : lo < hi) (inside : hi < n)
    (a b : Port) (positive : 0 < column) (rowPositive : 0 < row) (right : column < tileCount n - 1)
    (interior : 1 < column ∨ 2*n+1 ≤ row) :
    strokeFlux (edgeRowStroke n lo hi a b row) column + strokeFlux (edgeColumnStroke n lo hi a b column) row = 0 := by
  have loFits := ordered.trans inside
  have first := portRow_lt loFits a
  have second := portRow_lt inside b
  have distinct : portRow lo a ≠ portRow hi b := fun same => ordered.ne (portRow_injective same).1
  have loOrd := reflectedRow_disjoint loFits loFits a a
  have hiOrd := reflectedRow_disjoint inside loFits b a
  by_cases atLo : portRow lo a = row <;> by_cases atHi : portRow hi b = row <;>
    by_cases reflected : reflectedRow n lo a = row <;> by_cases lane : portColumn lo a = column <;>
    cases a <;> cases b <;>
    simp_all [edgeRowStroke, edgeColumnStroke, Port.isOutbound, strokeFlux_some] <;>
    (try split_ifs) <;> omega

theorem Track.flux_balanced {x : Leaf.Instance} {t : Track} (fits : t.fits x) (column row : Nat)
    (positive : 0 < column) (rowPositive : 0 < row) (right : column < tileCount (vertexCount x) - 1)
    (interior : 1 < column ∨ 2 * vertexCount x + 1 ≤ row) :
    strokeFlux (t.rowStroke (vertexCount x) row) column + strokeFlux (t.columnStroke (vertexCount x) column) row = 0 := by
  cases t with
  | empty => rfl
  | isolated v => exact isolated_flux fits.1 positive rowPositive interior
  | edge lo hi a b => exact edge_flux fits.1 fits.2.1 a b positive rowPositive right interior

private theorem strokeFlux_isSome {stroke : Option Stroke} {axis : Nat} (nonzero : strokeFlux stroke axis ≠ 0) :
    stroke.isSome = true := by
  cases stroke with
  | none => exact (nonzero rfl).elim
  | some _ => rfl

theorem lane_flux_balanced {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (positive : 0 < column) (rowPositive : 0 < row) (right : column < tileCount (vertexCount x) - 1)
    (interior : 1 < column ∨ 2 * vertexCount x + 1 ≤ row) :
    strokeFlux ((rowTrack x row).rowStroke (vertexCount x) row) column +
      strokeFlux ((columnTrack x column).columnStroke (vertexCount x) column) row = 0 := by
  have rowFits := rowTrack_fits valid row
  have colFits := columnTrack_fits valid column
  have rowFlow := Track.flux_balanced rowFits column row positive rowPositive right interior
  have colFlow := Track.flux_balanced colFits column row positive rowPositive right interior
  by_cases horizontal : strokeFlux ((rowTrack x row).rowStroke (vertexCount x) row) column = 0
  · by_cases vertical : strokeFlux ((columnTrack x column).columnStroke (vertexCount x) column) row = 0
    · simp [horizontal, vertical]
    · have companion : strokeFlux ((columnTrack x column).rowStroke (vertexCount x) row) column ≠ 0 := by omega
      rw [Track.row_agrees colFits (strokeFlux_isSome companion)]
      exact colFlow
  · have companion : strokeFlux ((rowTrack x row).columnStroke (vertexCount x) column) row ≠ 0 := by omega
    rw [Track.column_agrees rowFits (strokeFlux_isSome companion)]
    exact rowFlow

end TFNP.LeafToTwoDimensionalTucker
