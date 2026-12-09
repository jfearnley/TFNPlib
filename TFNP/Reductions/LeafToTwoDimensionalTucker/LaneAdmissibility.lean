import TFNP.Reductions.LeafToTwoDimensionalTucker.TrackFlow

/-! # A matching tile exists at each ordinary interior position -/

namespace TFNP.LeafToTwoDimensionalTucker

def strokeProfile (stroke : Option Stroke) (forward : Profile) (seam : Nat) : Profile :=
  if stroke.any (·.forward seam) then forward
  else if stroke.any (·.backward seam) then forward.reverse else .empty

theorem horizontalProfile_stroke {x : Leaf.Instance} (valid : x.valid = true) (column row : Nat) :
    horizontalProfile x column row =
      strokeProfile ((rowTrack x row).rowStroke (vertexCount x) row) .negativeFirst column := by
  have ⟨east, west⟩ := Track.rowStroke_spec (rowTrack_fits valid row) column row
  rw [rowTrack_routes] at east west
  simp [horizontalProfile, strokeProfile, east, west, Profile.reverse]

theorem verticalProfile_stroke (x : Leaf.Instance) (column row : Nat) :
    verticalProfile x column row =
      strokeProfile ((columnTrack x column).columnStroke (vertexCount x) column) .positiveFirst row := by
  have ⟨south, north⟩ := Track.columnStroke_spec (vertexCount x) (columnTrack x column) column row
  rw [columnTrack_routes] at south north
  simp [verticalProfile, strokeProfile, south, north, Profile.reverse]

private theorem stroke_no_opposite (stroke : Option Stroke) (i j : Nat)
    (forward : stroke.any (·.forward i) = true) (backward : stroke.any (·.backward j) = true) : False := by
  cases stroke with
  | none => contradiction
  | some s =>
    simp [Stroke.forward, Stroke.backward] at forward backward
    omega

private theorem strokeProfile_compatible (stroke : Option Stroke) (forward : Profile) (i j : Nat) :
    strokeProfile stroke forward i = .empty ∨ strokeProfile stroke forward j = .empty ∨
      strokeProfile stroke forward i = strokeProfile stroke forward j := by
  unfold strokeProfile
  split <;> split <;> try split <;> try split
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
    exact (stroke_no_opposite stroke i j (by assumption) (by assumption)).elim |
    exact (stroke_no_opposite stroke j i (by assumption) (by assumption)).elim

def Profile.sign (p forward : Profile) : Int := wireCount (p == forward) - wireCount (p == forward.reverse)

private theorem strokeProfile_sign (stroke : Option Stroke) {forward : Profile} (nonempty : forward ≠ .empty)
    (seam : Nat) : (strokeProfile stroke forward seam).sign forward =
      wireCount (stroke.any (·.forward seam)) - wireCount (stroke.any (·.backward seam)) := by
  cases forward with
  | empty => contradiction
  | positiveFirst | negativeFirst =>
    by_cases ahead : stroke.any (·.forward seam) = true <;> by_cases behind : stroke.any (·.backward seam) = true
    all_goals first | exact (stroke_no_opposite stroke seam seam ahead behind).elim |
      simp [strokeProfile, Profile.sign, Profile.reverse, wireCount, ahead, behind]

def WireProfiles.flux (p : WireProfiles) : Int :=
  p.right.sign .negativeFirst - p.left.sign .negativeFirst +
    p.bottom.sign .positiveFirst - p.top.sign .positiveFirst

private theorem WireProfiles.admissible_of_flux (p : WireProfiles) (balanced : p.flux = 0)
    (horizontal : p.left = .empty ∨ p.right = .empty ∨ p.left = p.right)
    (vertical : p.top = .empty ∨ p.bottom = .empty ∨ p.top = p.bottom) : p.admissible = true := by
  obtain ⟨top, right, bottom, left⟩ := p
  cases top <;> cases right <;> cases bottom <;> cases left <;>
    simp_all [WireProfiles.admissible, WireProfiles.flux, Profile.sign, Profile.reverse, wireCount]

theorem laneProfiles_admissible {x : Leaf.Instance} (valid : x.valid = true) {column row : Nat}
    (positive : 0 < column) (rowPositive : 0 < row) (right : column < tileCount (vertexCount x) - 1)
    (interior : 1 < column ∨ 2 * vertexCount x + 1 ≤ row) : (laneProfiles x column row).admissible = true := by
  let h := (rowTrack x row).rowStroke (vertexCount x) row
  let v := (columnTrack x column).columnStroke (vertexCount x) column
  have atL : (laneProfiles x column row).left = strokeProfile h .negativeFirst (column-1) := by
    simpa [laneProfiles, positive.ne'] using horizontalProfile_stroke valid (column-1) row
  have atR : (laneProfiles x column row).right = strokeProfile h .negativeFirst column :=
    horizontalProfile_stroke valid column row
  have atT : (laneProfiles x column row).top = strokeProfile v .positiveFirst (row-1) := by
    simpa [laneProfiles, rowPositive.ne'] using verticalProfile_stroke x column (row-1)
  have atB : (laneProfiles x column row).bottom = strokeProfile v .positiveFirst row :=
    verticalProfile_stroke x column row
  apply WireProfiles.admissible_of_flux
  · rw [WireProfiles.flux, atL, atR, atT, atB]
    repeat' rw [strokeProfile_sign _ (by decide)]
    have balanced : strokeFlux h column + strokeFlux v row = 0 :=
      lane_flux_balanced valid positive rowPositive right interior
    unfold strokeFlux at balanced
    omega
  · rw [atL, atR]
    exact strokeProfile_compatible h _ _ _
  · rw [atT, atB]
    exact strokeProfile_compatible v _ _ _

end TFNP.LeafToTwoDimensionalTucker
