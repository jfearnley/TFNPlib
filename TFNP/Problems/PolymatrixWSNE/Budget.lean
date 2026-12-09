import TFNP.Data.Polymatrix.Size

/-! # Witness budgets shared by polymatrix presentations -/

namespace TFNP.Polymatrix

def profileCutoffCoefficient : Nat := 10000 * 512 ^ 8

/-- Per-coordinate limit for rational probabilities, in encoded bits.
The polynomial accommodates coordinates of the projected circuit's fixed points. -/
def Game.profileCutoff (g : Game) : Nat :=
  let n := g.encodedSize + 1
  let n2 := n * n
  let n4 := n2 * n2
  let n8 := n4 * n4
  let n16 := n8 * n8
  let n32 := n16 * n16
  profileCutoffCoefficient * (n32 * n8)

theorem Game.profileCutoff_eq (g : Game) :
    g.profileCutoff = profileCutoffCoefficient * (g.encodedSize + 1) ^ 40 := by
  unfold Game.profileCutoff
  ring

end TFNP.Polymatrix
