import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.SnakeSymmetry

/-! # Preparing and padding antipodal grid axes -/

namespace TFNP.PlanarPath

/-- For an odd number of grid positions, duplicate the central ray once. -/
def evenWidthLast (last : Nat) : Nat := if last % 2 = 0 then last + 1 else last

def evenWidthDecode (last point : Nat) : Nat :=
  min last (if last % 2 = 0 && last / 2 < point then point - 1 else point)

theorem evenWidthLast_odd (last : Nat) : evenWidthLast last % 2 = 1 := by
  unfold evenWidthLast
  split <;> omega

theorem evenWidthDecode_reflect (last point : Nat) (fits : point ≤ evenWidthLast last) :
    evenWidthDecode last (evenWidthLast last - point) + evenWidthDecode last point = last := by
  by_cases even : last % 2 = 0
  · simp only [evenWidthLast, even, ↓reduceIte] at fits ⊢
    by_cases left : point ≤ last / 2
    · have right : last / 2 < last + 1 - point := by omega
      simp [evenWidthDecode, even, right, show ¬last / 2 < point by omega]
      omega
    · have right : ¬last / 2 < last + 1 - point := by omega
      simp [evenWidthDecode, even, right, show last / 2 < point by omega]
      omega
  · simp [evenWidthDecode, evenWidthLast, even] at fits ⊢

theorem evenWidthDecode_near (last p q : Nat) (close : p ≤ q + 1) :
    evenWidthDecode last p ≤ evenWidthDecode last q + 1 := by
  by_cases even : last % 2 = 0
  · by_cases left : last / 2 < p <;> by_cases right : last / 2 < q <;>
      simp [evenWidthDecode, even, left, right] <;> omega
  · simp [evenWidthDecode, even]
    omega

@[simp] theorem evenWidthDecode_zero (last : Nat) : evenWidthDecode last 0 = 0 := by
  simp [evenWidthDecode]

@[simp] theorem evenWidthDecode_last (last : Nat) : evenWidthDecode last (evenWidthLast last) = last := by
  simpa using evenWidthDecode_reflect last (evenWidthLast last) le_rfl

def symmetricFoldMargin (last : Nat) : Nat := last % 3

def symmetricFoldChunk (last : Nat) : Nat := (last + 2 * symmetricFoldMargin last) / 3

theorem symmetricFoldChunk_exact (last : Nat) :
    3 * symmetricFoldChunk last = last + 2 * symmetricFoldMargin last := by
  unfold symmetricFoldChunk symmetricFoldMargin
  omega

theorem symmetricFoldChunk_side {last : Nat} (large : 7 < last) (odd : last % 2 = 1) :
    3 ≤ symmetricFoldChunk last := by
  have exactSize := symmetricFoldChunk_exact last
  omega

theorem symmetricFoldBound_odd {last : Nat} (odd : last % 2 = 1) :
    (symmetricFoldChunk last + 2) % 2 = 1 := by
  have exactSize := symmetricFoldChunk_exact last
  omega

theorem symmetricFoldBound_decreases {last : Nat} (large : 7 < last) (odd : last % 2 = 1) :
    symmetricFoldChunk last + 2 < last := by
  have exactSize := symmetricFoldChunk_exact last
  have margin : symmetricFoldMargin last < 3 := Nat.mod_lt _ (by decide)
  omega

def finalAxisMargin (last : Nat) : Nat := (7 - last) / 2

theorem finalAxisMargin_exact {last : Nat} (small : last ≤ 7) (odd : last % 2 = 1) :
    last + 2 * finalAxisMargin last = 7 := by
  unfold finalAxisMargin
  omega

end TFNP.PlanarPath
