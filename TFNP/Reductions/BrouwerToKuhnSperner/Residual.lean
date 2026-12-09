import TFNP.Reductions.BrouwerToKuhnSperner.Color

/-! # A fully colored Kuhn simplex gives a small residual or a local violation -/

namespace TFNP.Brouwer

open ContinuousLocalOpt Kuhn LinearFixpoint RationalCircuit

theorem kuhnResidual_of_localBounds {n : Nat} {side : Int} {s : Simplex n}
    (domain : s.InChamber side) (x : Instance) (meshPositive : 0 < x.mesh)
    (fully : Function.Surjective (kuhnColor x.circuit x.mesh s))
    (localBounds : ∀ k : Fin (n+1), ∀ i : Fin n,
      |kuhnImage x.circuit x.mesh s 0 i - kuhnImage x.circuit x.mesh s k i| ≤
        (x.lipschitz : Rat) / (x.mesh : Rat)) (i : Fin n) :
    |kuhnImage x.circuit x.mesh s 0 i - (read (kuhnPoint x.mesh s 0) i.val).toRat| ≤
      ((x.lipschitz : Rat) + 2) / (x.mesh : Rat) := by
  obtain ⟨plus, plusColor⟩ := fully 0
  obtain ⟨minus, minusColor⟩ := fully i.rev.succ
  have low := (clamped_weight_signs domain x.circuit x.mesh meshPositive plus i).1 plusColor
  have high := (clamped_weight_signs domain x.circuit x.mesh meshPositive minus i).2 minusColor
  have nearPlus := abs_le.mp (one_mesh_distance domain x.mesh meshPositive 0 plus i)
  have nearMinus := abs_le.mp (one_mesh_distance domain x.mesh meshPositive 0 minus i)
  have imagePlus := abs_le.mp (localBounds plus i)
  have imageMinus := abs_le.mp (localBounds minus i)
  have den : (0 : Rat) < x.mesh := by exact_mod_cast meshPositive
  have meshNonnegative : (0 : Rat) ≤ 1/(x.mesh : Rat) := by positivity
  change |kuhnImage x.circuit x.mesh s 0 i - (read (kuhnPoint x.mesh s 0) i.val).toRat| ≤ _
  rw [abs_le, add_div, show (2 : Rat)/(x.mesh : Rat) = 1/(x.mesh : Rat)+1/(x.mesh : Rat) by ring]
  constructor <;> linarith [nearPlus.2, nearMinus.1, imagePlus.1, imageMinus.2]

end TFNP.Brouwer
