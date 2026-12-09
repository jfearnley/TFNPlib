import TFNP.Reductions.LeafToTwoDimensionalTucker.LaneAdmissibility

/-! # Where the interior routes meet the boundary and the vertex regions -/

namespace TFNP.LeafToTwoDimensionalTucker

private theorem strokeProfile_atZero {s : Stroke} (start : 0 < s.start) (finish : 0 < s.finish)
    (profile : Profile) : strokeProfile (some s) profile 0 = .empty := by
  simp [strokeProfile, Stroke.forward, Stroke.backward, start.ne', finish.ne']

theorem horizontalProfile_ordinary_left {x : Leaf.Instance} (valid : x.valid = true) {row : Nat}
    (ordinary : row < 2 * vertexCount x + 1) : horizontalProfile x 0 row = .empty := by
  rw [horizontalProfile_stroke valid]
  have fits := rowTrack_fits valid row
  generalize rowTrack x row = track at fits ⊢
  cases track with
  | empty => rfl
  | isolated v =>
    have least : 0 < portColumn v .outbound := by simp [portColumn]
    by_cases first : portRow v .outbound = row <;> by_cases second : portRow v .inbound = row <;>
      simp [Track.rowStroke, isolatedRowStroke, first, second] <;>
      first | rfl | apply strokeProfile_atZero <;> dsimp <;> omega
  | edge lo hi a b =>
    have lane := (portColumn_interior (by have := fits.1; have := fits.2.1; omega) (fits.1.trans fits.2.1) a).1
    have last : 0 < tileCount (vertexCount x) - 1 := by simp [tileCount]
    have reflected : reflectedRow (vertexCount x) lo a ≠ row := by
      have lo := portRow_lt (fits.1.trans fits.2.1) a
      unfold reflectedRow tileCount at *
      omega
    by_cases first : portRow lo a = row <;> by_cases second : portRow hi b = row <;>
      cases a <;> cases b <;>
      simp [Track.rowStroke, edgeRowStroke, Port.isOutbound, first, second, reflected] <;>
      first | rfl | apply strokeProfile_atZero <;> dsimp <;> omega

theorem verticalProfile_outsideLanes (x : Leaf.Instance) (column row : Nat)
    (outside : column < 3 ∨ 3 + 2 * vertexCount x ≤ column) : verticalProfile x column row = .empty := by
  have empty : columnOwner (vertexCount x) column = none := by
    simp only [columnOwner, Bool.and_eq_true, decide_eq_true_eq]
    split
    · omega
    · rfl
  simp [verticalProfile, columnRoutes, empty, crosses]

private theorem Track.verticalEndpoints {x : Leaf.Instance} {t : Track} (fits : t.fits x) {column : Nat}
    {s : Stroke} (h : t.columnStroke (vertexCount x) column = some s) :
    (0 < s.start ∧ s.start < tileCount (vertexCount x) - 1) ∧
      (0 < s.finish ∧ s.finish < tileCount (vertexCount x) - 1) := by
  cases t with
  | empty => contradiction
  | isolated v =>
    have out := portRow_lt fits.1 .outbound
    have inc := portRow_lt fits.1 .inbound
    simp only [Track.columnStroke, isolatedColumnStroke] at h
    split at h
    · rcases Option.some.inj h with rfl
      simp [portRow, tileCount] at *
      omega
    · contradiction
  | edge lo hi a b =>
    have first := portRow_lt (fits.1.trans fits.2.1) a
    have second := portRow_lt fits.2.1 b
    by_cases lane : portColumn lo a = column
    · cases a <;> cases b <;> simp [Track.columnStroke, edgeColumnStroke, Port.isOutbound, lane] at h <;>
        subst s <;> simp [portRow, reflectedRow, tileCount] at * <;> omega
    · simp [Track.columnStroke, edgeColumnStroke, lane] at h

theorem verticalProfile_top (x : Leaf.Instance) (valid : x.valid = true) (column : Nat) :
    verticalProfile x column 0 = .empty := by
  rw [verticalProfile_stroke]
  have fits := columnTrack_fits valid column
  cases stroke : (columnTrack x column).columnStroke (vertexCount x) column with
  | none => rfl
  | some s =>
    obtain ⟨⟨start, _⟩, finish, _⟩ := Track.verticalEndpoints fits stroke
    exact strokeProfile_atZero start finish _

theorem verticalProfile_bottom (x : Leaf.Instance) (valid : x.valid = true) (column : Nat) :
    verticalProfile x column (tileCount (vertexCount x) - 1 - 1) = .empty := by
  rw [verticalProfile_stroke]
  have fits := columnTrack_fits valid column
  cases stroke : (columnTrack x column).columnStroke (vertexCount x) column with
  | none => rfl
  | some s =>
    obtain ⟨⟨_, start⟩, _, finish⟩ := Track.verticalEndpoints fits stroke
    have pastStart : ¬tileCount (vertexCount x) - 1 - 1 < s.start := by omega
    have pastFinish : ¬tileCount (vertexCount x) - 1 - 1 < s.finish := by omega
    simp [strokeProfile, Stroke.forward, Stroke.backward, pastStart, pastFinish]

end TFNP.LeafToTwoDimensionalTucker
