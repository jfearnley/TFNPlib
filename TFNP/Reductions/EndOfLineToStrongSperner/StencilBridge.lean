import TFNP.Reductions.EndOfLineToStrongSperner.PathColorStencil

/-! # Neighboring path charts agree on the strip joining them -/

namespace TFNP.PlanarPath

theorem stencil_east_on_path (incoming outgoing : Option Travel) (a b : Int)
    (painted : stencilColor ((incoming,outgoing),a,b) = .east) :
    (a = 0 ∧ b = 0 ∧ (incoming.isSome = true ∨ outgoing.isSome = true)) ∨
      (∃ u, incoming = some u ∧ u.flip.dx = a ∧ u.flip.dy = b) ∨
      (∃ v, outgoing = some v ∧ v.dx = a ∧ v.dy = b) := by
  unfold stencilColor at painted
  dsimp only at painted
  split at painted
  · rename_i seen
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at seen
    rcases seen with (inRay | outRay) | center
    · right; left
      cases incoming with
      | none => contradiction
      | some u =>
        have coords : u.flip.dx = a ∧ u.flip.dy = b := by
          simpa only [Option.any_some,Travel.matches,Bool.and_eq_true,beq_iff_eq] using inRay
        exact ⟨u,rfl,coords⟩
    · right; right
      cases outgoing with
      | none => contradiction
      | some v =>
        have coords : v.dx = a ∧ v.dy = b := by
          simpa only [Option.any_some,Travel.matches,Bool.and_eq_true,beq_iff_eq] using outRay
        exact ⟨v,rfl,coords⟩
    · exact Or.inl ⟨center.1.1,center.1.2,center.2⟩
  · have impossible (b : Bool) : (if b then BrouwerColor.north else .negative) ≠ .east := by
      cases b <;> decide
    exact (impossible _ painted).elim

theorem stencil_outbound_optional (incoming : Option Travel) (outgoing : Travel)
    (noReverse : ∀ i, incoming = some i → i.flip ≠ outgoing)
    (offset : Int) (small : -1 ≤ offset ∧ offset ≤ 1) :
    stencilColor ((incoming,some outgoing),outgoing.dx-offset*outgoing.dy,
      outgoing.dy+offset*outgoing.dx) = lineSide offset := by
  cases incoming with
  | some i => exact stencil_outbound i outgoing (noReverse i rfl) offset small
  | none =>
    have casesOffset : offset = -1 ∨ offset = 0 ∨ offset = 1 := by omega
    rcases casesOffset with rfl | rfl | rfl <;> cases outgoing <;> decide

theorem stencil_inbound_optional (incoming : Travel) (outgoing : Option Travel)
    (noReverse : ∀ o, outgoing = some o → incoming.flip ≠ o)
    (offset : Int) (small : -1 ≤ offset ∧ offset ≤ 1) :
    stencilColor ((some incoming,outgoing),-incoming.dx-offset*incoming.dy,
      -incoming.dy+offset*incoming.dx) = lineSide offset := by
  cases outgoing with
  | some o => exact stencil_inbound incoming o (noReverse o rfl) offset small
  | none =>
    have casesOffset : offset = -1 ∨ offset = 0 ∨ offset = 1 := by omega
    rcases casesOffset with rfl | rfl | rfl <;> cases incoming <;> decide

theorem stencil_bridge (direction : Travel) (incoming outgoing : Option Travel)
    (noReverseBefore : ∀ i, incoming = some i → i.flip ≠ direction)
    (noReverseAfter : ∀ o, outgoing = some o → direction.flip ≠ o)
    (a b : Int) (aSmall : -1 ≤ a ∧ a ≤ 1) (bSmall : -1 ≤ b ∧ b ≤ 1) :
    ¬touchesAllColors
      [stencilColor ((incoming,some direction),direction.dx-a*direction.dy,direction.dy+a*direction.dx),
       stencilColor ((some direction,outgoing),-direction.dx-a*direction.dy,-direction.dy+a*direction.dx),
       stencilColor ((incoming,some direction),direction.dx-b*direction.dy,direction.dy+b*direction.dx),
       stencilColor ((some direction,outgoing),-direction.dx-b*direction.dy,-direction.dy+b*direction.dx)] := by
  rw [stencil_outbound_optional incoming direction noReverseBefore a aSmall,
    stencil_inbound_optional direction outgoing noReverseAfter a aSmall,
    stencil_outbound_optional incoming direction noReverseBefore b bSmall,
    stencil_inbound_optional direction outgoing noReverseAfter b bSmall]
  have aCases : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have bCases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  unfold touchesAllColors
  rcases aCases with rfl | rfl | rfl <;> rcases bCases with rfl | rfl | rfl <;> decide

end TFNP.PlanarPath
