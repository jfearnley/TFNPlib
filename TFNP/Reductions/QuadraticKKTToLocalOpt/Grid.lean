import TFNP.Reductions.QuadraticKKTToLocalOpt.Cost
import TFNP.Reductions.QuadraticKKTToLocalOpt.Recovery
import TFNP.Data.GridCoordinates

/-!
# Polynomial-time coordinate moves on the dyadic box grid

Each field represents one coordinate. Out-of-range fields are read as the
upper endpoint, so every circuit vertex denotes a grid point. The next
vertex represents a point of minimum cost among the current point and all
single-coordinate neighbours.
-/

namespace TFNP.QuadraticKKT.GridSearch

open PTime.Encoding LinearFixpoint RationalCircuit Kuhn

def Grid.axes (g : Grid) : List Unit :=
  g.linear.flatMap fun _ => g.width

def Grid.decode (g : Grid) (w : Bits) : List Nat :=
  (readSlots (g.width, g.linear.map fun _ => (), w)).map (min g.mesh)

def Grid.down (g : Grid) (p : List Nat) (i : Nat) : List Nat :=
  p.set i (min g.mesh (coordinateAt p i - 1))

def Grid.up (g : Grid) (p : List Nat) (i : Nat) : List Nat :=
  p.set i (min g.mesh (coordinateAt p i + 1))

def Grid.neighbors (g : Grid) (p : List Nat) : List (List Nat) :=
  (List.range p.length).flatMap fun i => [g.down p i, g.up p i]

def Grid.cheapest (g : Grid) (best : List Nat) : List (List Nat) → List Nat
  | [] => best
  | candidate :: rest =>
    g.cheapest (if g.cost candidate < g.cost best then candidate else best) rest

def Grid.next (input : Grid × Bits) : Bits :=
  let (g, w) := input
  let p := g.decode w
  writeSlots (g.width, g.cheapest p (g.neighbors p))

def Grid.costBits (input : Grid × Bits) : Bits :=
  let (g, w) := input
  (writeSlot (g.costWidth, g.cost (g.decode w))).reverse

theorem Grid.axes_length (g : Grid) : g.axes.length = g.linear.length * g.width.length := by
  simp [Grid.axes, List.length_flatMap]

theorem Grid.decode_length (g : Grid) (w : Bits) : (g.decode w).length = g.linear.length := by
  simp [Grid.decode, readSlots]

theorem Grid.decode_bounded (g : Grid) (w : Bits) : ∀ k ∈ g.decode w, k ≤ g.mesh := by
  intro k member
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp member
  exact min_le_left ..

theorem Grid.cheapest_member (g : Grid) (p : List Nat) (qs : List (List Nat)) :
    g.cheapest p qs ∈ p :: qs := by
  induction qs generalizing p with
  | nil => exact List.mem_cons_self
  | cons q qs ih =>
    simp only [Grid.cheapest]
    split
    · exact List.mem_cons_of_mem _ (ih q)
    · rcases List.mem_cons.mp (ih p) with head | tail
      · exact List.mem_cons.mpr (Or.inl head)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)

theorem Grid.cheapest_le (g : Grid) (p : List Nat) (qs : List (List Nat)) :
    ∀ q ∈ p :: qs, g.cost (g.cheapest p qs) ≤ g.cost q := by
  induction qs generalizing p with
  | nil => simp [Grid.cheapest]
  | cons q qs ih =>
    intro a member
    rcases List.mem_cons.mp member with equal | member
    · subst a
      by_cases improves : g.cost q < g.cost p
      · rw [Grid.cheapest, ite_eq_left improves]
        exact (ih q q List.mem_cons_self).trans improves.le
      · rw [Grid.cheapest, ite_eq_right improves]
        exact ih p p List.mem_cons_self
    · by_cases improves : g.cost q < g.cost p
      · rw [Grid.cheapest, ite_eq_left improves]
        exact ih q a member
      · rw [Grid.cheapest, ite_eq_right improves]
        rcases List.mem_cons.mp member with rfl | later
        · exact (ih p p List.mem_cons_self).trans (Nat.le_of_not_gt improves)
        · exact ih p a (List.mem_cons_of_mem _ later)

private theorem bounded_set (p : List Nat) (mesh k i : Nat)
    (hp : ∀ v ∈ p, v ≤ mesh) (hk : k ≤ mesh) : ∀ v ∈ p.set i k, v ≤ mesh := by
  induction p generalizing i with
  | nil => simp
  | cons a p ih =>
    cases i with
    | zero =>
      intro v h
      rcases List.mem_cons.mp h with rfl | tail
      · exact hk
      · exact hp _ (List.mem_cons_of_mem _ tail)
    | succ i =>
      intro v h
      rcases List.mem_cons.mp h with rfl | tail
      · exact hp _ List.mem_cons_self
      · exact ih i (fun v present => hp v (List.mem_cons_of_mem _ present)) v tail

private theorem Grid.neighbor_shape (g : Grid) (p : List Nat)
    (fits : ∀ k ∈ p, k ≤ g.mesh) (q : List Nat) (h : q ∈ g.neighbors p) :
    q.length = p.length ∧ ∀ k ∈ q, k ≤ g.mesh := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨List.length_set, bounded_set p _ _ _ fits (min_le_left ..)⟩
  · exact ⟨List.length_set, bounded_set p _ _ _ fits (min_le_left ..)⟩

theorem Grid.next_shape (g : Grid) (w : Bits) :
    let p := g.decode w
    let q := g.cheapest p (g.neighbors p)
    q.length = g.linear.length ∧ ∀ k ∈ q, k ≤ g.mesh := by
  let p := g.decode w
  change (g.cheapest p (g.neighbors p)).length = g.linear.length ∧
    ∀ k ∈ g.cheapest p (g.neighbors p), k ≤ g.mesh
  rcases List.mem_cons.mp (g.cheapest_member p (g.neighbors p)) with same | member
  · rw [same]
    exact ⟨g.decode_length w, g.decode_bounded w⟩
  · obtain ⟨len, bounds⟩ := g.neighbor_shape p (g.decode_bounded w) _ member
    exact ⟨len.trans (g.decode_length w), bounds⟩

theorem Grid.next_length (g : Grid) (w : Bits) : (Grid.next (g,w)).length = g.axes.length := by
  simp [Grid.next, writeSlots_eq, Grid.axes_length, (g.next_shape w).1]

theorem Grid.costBits_length (g : Grid) (w : Bits) :
    (Grid.costBits (g,w)).length = g.costWidth.length := by
  simp [Grid.costBits, writeSlot_eq]

theorem decode_next (g : Instance) (w : Bits) :
    let grid := makeGrid g
    let p := grid.decode w
    grid.decode (Grid.next (grid,w)) = grid.cheapest p (grid.neighbors p) := by
  let grid := makeGrid g
  let p := grid.decode w
  let q := grid.cheapest p (grid.neighbors p)
  have shape := grid.next_shape w
  have len : q.length = grid.linear.length := shape.1
  have bounds : ∀ k ∈ q, k ≤ grid.mesh := shape.2
  have fits : ∀ k ∈ q, k < 2 ^ grid.width.length :=
    fun k hk => (bounds k hk).trans_lt (Grid.mesh_lt_capacity g)
  change ((readSlots (grid.width, grid.linear.map (fun _ => ()), writeSlots (grid.width,q))).map
    (min grid.mesh)) = q
  rw [readSlots_eq, writeSlots_eq, List.length_map, ← len, decodeSlots_encodeSlots _ _ fits]
  calc
    q.map (min grid.mesh) = q.map id := List.map_congr_left (fun k hk => min_eq_right (bounds k hk))
    _ = q := List.map_id _

theorem Grid.costBits_value (g : Grid) (w : Bits) :
    LocalOpt.unsigned (Grid.costBits (g,w)) = g.cost (g.decode w) := by
  rw [Grid.costBits, GridCoordinates.unsigned_reverse, writeSlot_eq]
  exact decodeSlot_encodeSlot _ _ (g.cost_fits _ (g.decode_bounded w))

private theorem coordinateAt_set (p : List Nat) (i k : Nat) (inside : i < p.length) :
    coordinateAt (p.set i k) = Function.update (coordinateAt p) i k := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [coordinateAt, List.getElem?_set_self inside]
  · simp [coordinateAt, List.getElem?_set_ne (Ne.symm eq), eq]

theorem Grid.point_coordinates (g : Instance) (w : Bits) :
    let grid := makeGrid g
    let p := grid.decode w
    let point := samplePoint grid.mesh p
    (fun i => (read point i).toRat) = fun i => (coordinateAt p i : Rat) / grid.mesh := by
  dsimp only
  funext i
  by_cases hi : i < ((makeGrid g).decode w).length
  · exact samplePoint_read _ _ _ hi
  · have h1 : ((makeGrid g).decode w).length ≤ i := Nat.le_of_not_gt hi
    have h2 : (samplePoint (makeGrid g).mesh ((makeGrid g).decode w)).length ≤ i := by simpa using h1
    simp [coordinateAt, RationalCircuit.read, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

theorem coordinate_minimum (g : Instance) (valid : g.valid = true) (w : Bits)
    (stable : (makeGrid g).cost ((makeGrid g).decode w) ≤
      (makeGrid g).cost ((makeGrid g).decode (Grid.next (makeGrid g,w)))) :
    let grid := makeGrid g
    let p := grid.decode w
    let x := fun i => (coordinateAt p i : Rat) / grid.mesh
    let step := 1 / (grid.mesh : Rat)
    ∀ i < p.length,
      (0 < x i → g.objective x ≤ g.objective (Function.update x i (x i + (-step)))) ∧
      (x i < 1 → g.objective x ≤ g.objective (Function.update x i (x i + step))) := by
  let grid := makeGrid g
  let p := grid.decode w
  let x := fun i => (coordinateAt p i : Rat) / grid.mesh
  let step := 1 / (grid.mesh : Rat)
  have meshPos : 0 < grid.mesh := by
    change 0 < (makeGrid g).mesh
    rw [makeGrid_mesh]
    exact gridMesh_positive _
  have den : (0 : Rat) < grid.mesh := by exact_mod_cast meshPos
  rw [decode_next] at stable
  have noLower (q : List Nat) (member : q ∈ grid.neighbors p) :
      g.objective x ≤ g.objective (fun i => (coordinateAt q i : Rat) / grid.mesh) :=
    (cost_le_iff g valid p q (grid.decode_bounded w)
      (grid.neighbor_shape _ (grid.decode_bounded w) q member).2).mp
      (stable.trans (grid.cheapest_le p (grid.neighbors p) q (List.mem_cons_of_mem _ member)))
  change ∀ i < p.length,
    (0 < x i → g.objective x ≤ g.objective (Function.update x i (x i + (-step)))) ∧
    (x i < 1 → g.objective x ≤ g.objective (Function.update x i (x i + step)))
  intro i hi
  have member (q : List Nat) (h : q ∈ [grid.down p i, grid.up p i]) : q ∈ grid.neighbors p :=
    List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, h⟩
  have bounded := coordinates_bounded p grid.mesh (grid.decode_bounded w) i
  have valueAfter (k : Nat) :
      (fun j => (coordinateAt (p.set i k) j : Rat) / grid.mesh) =
        Function.update x i ((k : Rat) / grid.mesh) := by
    funext j
    rw [coordinateAt_set p i k hi]
    by_cases eq : j = i <;> simp [x, eq]
  constructor
  · intro above
    have nonzero : 0 < coordinateAt p i := by
      have pos := (div_pos_iff_of_pos_right den).mp above
      exact_mod_cast pos
    have floor : min grid.mesh (coordinateAt p i - 1) = coordinateAt p i - 1 := min_eq_right (by omega)
    have order := noLower (grid.down p i) (member _ (by simp))
    rw [Grid.down, floor, valueAfter] at order
    have value : ((coordinateAt p i - 1 : Nat) : Rat) / grid.mesh = x i + (-step) := by
      rw [Nat.cast_sub (by omega)]
      simp only [Nat.cast_one, x, step, sub_eq_add_neg, add_div, neg_div]
    rwa [value] at order
  · intro below
    have before : coordinateAt p i < grid.mesh := by
      have lt := (div_lt_iff₀ den).mp below
      rw [one_mul] at lt
      exact_mod_cast lt
    have ceil : min grid.mesh (coordinateAt p i + 1) = coordinateAt p i + 1 := min_eq_right (by omega)
    have order := noLower (grid.up p i) (member _ (by simp))
    rw [Grid.up, ceil, valueAfter] at order
    have value : ((coordinateAt p i + 1 : Nat) : Rat) / grid.mesh = x i + step := by
      simp only [Nat.cast_add, Nat.cast_one, add_div, x, step]
    rwa [value] at order

end TFNP.QuadraticKKT.GridSearch
