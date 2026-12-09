import TFNP.Reductions.LeafToTwoDimensionalTucker.StrokeQueries

/-! # Agreement between the row and column queries about a route -/

namespace TFNP.LeafToTwoDimensionalTucker

open LocalOpt (unsigned)

inductive Track where
  | empty
  | isolated (v : Nat)
  | edge (lo hi : Nat) (a b : Port)
  deriving DecidableEq

def Track.routes (n : Nat) : Track → List (List TilePoint)
  | .empty => []
  | .isolated v => isolatedRoutes v
  | .edge lo hi a b => edgeRoutes n lo hi a b

def Track.fits (x : Leaf.Instance) : Track → Prop
  | .empty => True
  | .isolated v => v < vertexCount x ∧ portNeighbor x (vertexBits x v) .outbound = none
  | .edge lo hi a b =>
    lo < hi ∧ hi < vertexCount x ∧
      portNeighbor x (vertexBits x lo) a = some (vertexBits x hi) ∧
      portNeighbor x (vertexBits x hi) b = some (vertexBits x lo)

def portTrack (x : Leaf.Instance) (v : Nat) (p : Port) : Track :=
  let bits := vertexBits x v
  if (portNeighbor x bits .outbound).isNone then .isolated v
  else
    match portNeighbor x bits p with
    | none => .empty
    | some other =>
      let w := unsigned other
      let opposite := portFor x other bits
      if v < w then .edge v w p opposite else .edge w v opposite p

def rowTrack (x : Leaf.Instance) (row : Nat) : Track :=
  let (_, v, p) := rowOwner (vertexCount x) row
  portTrack x v p

def columnTrack (x : Leaf.Instance) (column : Nat) : Track :=
  match columnOwner (vertexCount x) column with
  | none => .empty
  | some (v, p) => portTrack x v p

theorem portTrack_routes {x : Leaf.Instance} {v : Nat} (inside : v < vertexCount x) (p : Port) :
    (portTrack x v p).routes (vertexCount x) = portRoutes x v p := by
  by_cases isolated : (portNeighbor x (vertexBits x v) .outbound).isNone = true
  · simp [portTrack, Track.routes, portRoutes, isolated]
  · cases edge : portNeighbor x (vertexBits x v) p with
    | none => simp [portTrack, Track.routes, portRoutes, routesAtPort, isolated, edge]
    | some w =>
      by_cases order : v < unsigned w <;>
        simp [portTrack, Track.routes, portRoutes, routesAtPort, isolated, edge, unsigned_vertexBits inside,
          order, vertexCount]

private theorem portTrack_on_edge {x : Leaf.Instance} {lo hi : Nat} {a b : Port}
    (fits : (Track.edge lo hi a b).fits x) :
    portTrack x lo a = .edge lo hi a b ∧ portTrack x hi b = .edge lo hi a b := by
  obtain ⟨order, inside, forward, backward⟩ := fits
  have outLo := portNeighbor_has_outbound forward
  have outHi := portNeighbor_has_outbound backward
  refine ⟨?_, ?_⟩
  · simp [portTrack, forward, portFor_unique x _ _ _ backward, order, unsigned_vertexBits inside,
      Option.isNone_eq_false_iff.mpr outLo]
  · simp [portTrack, backward, portFor_unique x _ _ _ forward, order.not_gt, unsigned_vertexBits (order.trans inside),
      Option.isNone_eq_false_iff.mpr outHi]

theorem portTrack_fits {x : Leaf.Instance} (valid : x.valid = true) {v : Nat}
    (inside : v < vertexCount x) (p : Port) : (portTrack x v p).fits x := by
  cases first : portNeighbor x (vertexBits x v) .outbound with
  | none => simp [portTrack, Track.fits, first, inside]
  | some _ =>
    cases edge : portNeighbor x (vertexBits x v) p with
    | none => simp [portTrack, Track.fits, first, edge]
    | some w =>
      obtain ⟨wInside, different⟩ := neighbor_position valid inside edge
      have wWidth := portNeighbor_width valid edge
      have wCode : vertexBits x (unsigned w) = w :=
        LocalOpt.unsigned_injective_of_length_eq ((vertexBits_length _ _).trans wWidth.symm)
          (unsigned_vertexBits wInside)
      have adj := (portNeighbor_mem_iff x (vertexBits x v) w).mp (by cases p <;> simp_all)
      have adjRev : x.adjacent w (vertexBits x v) = true := by
        simp only [Leaf.Instance.adjacent, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at adj ⊢
        exact ⟨⟨adj.1.1.symm, adj.2⟩, adj.1.2⟩
      have rev := portFor_selects x adjRev
      rcases different.lt_or_gt with order | order
      · simpa [portTrack, Track.fits, first, edge, order, wCode] using
          And.intro order (And.intro wInside (And.intro edge rev))
      · simpa [portTrack, Track.fits, first, edge, order.not_gt, wCode] using
          And.intro order (And.intro inside (And.intro rev edge))

theorem rowTrack_fits {x : Leaf.Instance} (valid : x.valid = true) (row : Nat) : (rowTrack x row).fits x :=
  portTrack_fits valid (rowOwner_vertex_lt _ _ (Nat.two_pow_pos _)) _

theorem rowTrack_routes (x : Leaf.Instance) (row : Nat) :
    (rowTrack x row).routes (vertexCount x) = rowRoutes x row :=
  portTrack_routes (rowOwner_vertex_lt _ _ (Nat.two_pow_pos _)) _

private theorem columnOwner_inside {n col v : Nat} {p : Port} (h : columnOwner n col = some (v,p)) : v < n := by
  unfold columnOwner at h
  split at h
  · rename_i range
    simp only [Bool.and_eq_true, decide_eq_true_eq] at range
    have num := congrArg Prod.fst (Option.some.inj h)
    change (col - 3) / 2 = v at num
    omega
  · contradiction

theorem columnTrack_fits {x : Leaf.Instance} (valid : x.valid = true) (column : Nat) :
    (columnTrack x column).fits x := by
  cases owner : columnOwner (vertexCount x) column with
  | none => simp [columnTrack, Track.fits, owner]
  | some pair =>
    obtain ⟨v, p⟩ := pair
    simpa [columnTrack, owner] using portTrack_fits valid (columnOwner_inside owner) p

theorem columnTrack_routes (x : Leaf.Instance) (column : Nat) :
    (columnTrack x column).routes (vertexCount x) = columnRoutes x column := by
  cases owner : columnOwner (vertexCount x) column with
  | none => simp [columnTrack, columnRoutes, Track.routes, owner]
  | some pair =>
    obtain ⟨v, p⟩ := pair
    simpa [columnTrack, columnRoutes, owner] using portTrack_routes (columnOwner_inside owner) p

def Track.rowStroke (n row : Nat) : Track → Option Stroke
  | .empty => none
  | .isolated v => isolatedRowStroke v row
  | .edge lo hi a b => edgeRowStroke n lo hi a b row

def Track.columnStroke (n column : Nat) : Track → Option Stroke
  | .empty => none
  | .isolated v => isolatedColumnStroke v column
  | .edge lo hi a b => edgeColumnStroke n lo hi a b column

theorem Track.rowStroke_spec {x : Leaf.Instance} {t : Track} (fits : t.fits x) (column row : Nat) :
    let routes := t.routes (vertexCount x)
    let stroke := t.rowStroke (vertexCount x) row
    crosses routes (crossesEast column row) = stroke.any (·.forward column) ∧
    crosses routes (crossesWest column row) = stroke.any (·.backward column) := by
  cases t with
  | empty => simp [Track.routes, Track.rowStroke, crosses]
  | isolated v => exact isolatedRowStroke_spec _ _ _
  | edge lo hi a b => exact edgeRowStroke_spec fits.1 fits.2.1 _ _ _ _

theorem Track.columnStroke_spec (n : Nat) (t : Track) (column row : Nat) :
    let routes := t.routes n
    let stroke := t.columnStroke n column
    crosses routes (crossesSouth column row) = stroke.any (·.forward row) ∧
    crosses routes (crossesNorth column row) = stroke.any (·.backward row) := by
  cases t with
  | empty => simp [Track.routes, Track.columnStroke, crosses]
  | isolated v => exact isolatedColumnStroke_spec _ _ _
  | edge lo hi a b => exact edgeColumnStroke_spec _ _ _ _ _ _ _

theorem Track.column_agrees {x : Leaf.Instance} {t : Track} (fits : t.fits x) {column : Nat}
    (occupied : (t.columnStroke (vertexCount x) column).isSome = true) : columnTrack x column = t := by
  cases t with
  | empty => contradiction
  | isolated v =>
    obtain ⟨inside, isolated⟩ := fits
    have lane : column = portColumn v .outbound := by
      by_contra h
      simp [Track.columnStroke, isolatedColumnStroke, Ne.symm h] at occupied
    rw [lane]
    simp [columnTrack, columnOwner_portColumn inside, portTrack, isolated]
  | edge lo hi a b =>
    have lane : column = portColumn lo a := by
      by_contra h
      simp [Track.columnStroke, edgeColumnStroke, Ne.symm h] at occupied
    rw [lane]
    simpa only [columnTrack, columnOwner_portColumn (fits.1.trans fits.2.1)] using (portTrack_on_edge fits).1

theorem Track.row_agrees {x : Leaf.Instance} {t : Track} (fits : t.fits x) {row : Nat}
    (occupied : (t.rowStroke (vertexCount x) row).isSome = true) : rowTrack x row = t := by
  cases t with
  | empty => contradiction
  | isolated v =>
    obtain ⟨inside, isolated⟩ := fits
    by_cases atOut : portRow v .outbound = row
    · rw [← atOut]
      simp [rowTrack, rowOwner_portRow inside, portTrack, isolated]
    · by_cases atIn : portRow v .inbound = row
      · rw [← atIn]
        simp [rowTrack, rowOwner_portRow inside, portTrack, isolated]
      · simp [Track.rowStroke, isolatedRowStroke, atOut, atIn] at occupied
  | edge lo hi a b =>
    have loFits := fits.1.trans fits.2.1
    obtain ⟨atLo, atHi⟩ := portTrack_on_edge fits
    by_cases loRow : portRow lo a = row
    · rw [← loRow]
      simpa only [rowTrack, rowOwner_portRow loFits] using atLo
    · by_cases hiRow : portRow hi b = row
      · rw [← hiRow]
        simpa only [rowTrack, rowOwner_portRow fits.2.1] using atHi
      · by_cases refRow : reflectedRow (vertexCount x) lo a = row
        · rw [← refRow]
          simpa only [rowTrack, rowOwner_reflectedRow loFits] using atLo
        · simp [Track.rowStroke, edgeRowStroke, loRow, hiRow, refRow] at occupied

end TFNP.LeafToTwoDimensionalTucker
