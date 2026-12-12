import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation.Construction
import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeOneColumnSimulation.Recovery

/-! # Rational recovery after a type-two column simulation -/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation

open Polymatrix
open TypeOneColumnSimulation (normalizeWeights)

def rawColumnWeight (threshold : Rational) (selected : List Nat) (actions : List ColumnAction)
    (weights : List Rational) (j : Nat) : Rational :=
  if selected.contains j then
    let first := probabilityAt weights (actions.idxOf (.copy j .first))
    let second := probabilityAt weights (actions.idxOf (.copy j .second))
    let third := probabilityAt weights (actions.idxOf (.copy j .third))
    if threshold.le (sumRaw [first, second, third]) then first else Rational.zero
  else probabilityAt weights (actions.idxOf (.original j))

def recover (ε : Rational) (rows columns : List Unit) (a : PayoffMatrix) (p : Profile) : Profile :=
  let parts := (List.range columns.length).partition (selectedColumn a)
  let rs := rowActions parts.1 rows.length
  let cs := columnActions parts.1 parts.2
  let rowWeights := (List.range rows.length).map fun i => p.prob 0 (rs.idxOf (.original i))
  let columnWeights := (List.range columns.length).map (rawColumnWeight (ε.mulRaw ⟨18, 1⟩) parts.1 cs (p.row 1))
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

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.TypeTwoColumnSimulation
