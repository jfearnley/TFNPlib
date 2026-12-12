import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Construction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Recovery

/-! # Rational recovery after a dual column simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (normalizeWeights)

/-- The simulated action carrying the recovered probability of an original column. -/
def probabilityColumn (selected : List Pair) (j : Nat) : ColumnAction :=
  match selected.find? (fun p => p.left == j || p.right == j) with
  | none => .original j
  | some p => .part p (p.right == j)

def rawColumnWeight (threshold : Rational) (selected : List Pair) (actions : List ColumnAction)
    (weights : List Rational) (j : Nat) : Rational :=
  let label := probabilityColumn selected j
  let q := probabilityAt weights (actions.idxOf label)
  match label with
  | .part _ _ => if threshold.le q then q else Rational.zero
  | _ => q

def recover (ε : Rational) (rows columns : List Unit) (a : PayoffMatrix) (p : Profile) : Profile :=
  let selected := pairs rows.length columns.length a
  let rs := rowActions selected rows.length
  let cs := columnActions selected (untouchedColumns selected columns.length)
  let rowWeights := (List.range rows.length).map fun i => p.prob 0 (rs.idxOf (.original i))
  let columnWeights := (List.range columns.length).map (rawColumnWeight (ε.mulRaw ⟨3, 1⟩) selected cs (p.row 1))
  [normalizeWeights rowWeights, normalizeWeights columnWeights]

def recoverPlayer (ε : Rational) (columnPlayer : Bool) (g : Game) (p : Profile) : Profile :=
  match g.actions, g.edges with
  | [rows, columns], [edge] =>
    if columnPlayer then
      match recover ε columns rows edge.rightPayoff [p.row 1, p.row 0] with
      | [left, right] => [right, left]
      | _ => p
    else recover ε rows columns edge.leftPayoff p
  | _, _ => p

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
