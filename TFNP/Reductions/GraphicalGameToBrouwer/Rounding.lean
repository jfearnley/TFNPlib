import TFNP.Reductions.GraphicalGameToBrouwer.Construction

/-! # Snap probabilities close to the boundary to pure actions -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame

def snap (step : Nat) (q : Rational) : Rational :=
  if q.le ⟨1, step⟩ then Rational.zero
  else if (⟨Int.ofNat (step - 1), step⟩ : Rational).le q then Rational.one
  else q

structure RecoveryInput where
  tolerance : Rational
  game : Game
  answer : Brouwer.Answer
  deriving PTime.Encoding.BinaryEncoding

def recover (input : RecoveryInput) : Profile :=
  match input.answer with
  | .approximate sample => sample.point.map (snap (precision input.tolerance input.game))
  | _ => []

end TFNP.GraphicalGameToBrouwer
