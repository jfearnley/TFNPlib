import TFNP.Data.Circuit.RationalTrace.Basic
import TFNP.Data.Polymatrix.Profiles

/-! # Assigning a circuit coordinate to every polymatrix action -/

namespace TFNP.Polymatrix

open RationalCircuit

/-- Coordinates are in player order and then in action order. -/
def Game.actionPairs (g : Game) : List (Nat × Nat) :=
  (List.range g.actions.length).flatMap fun i => (List.range (g.actionCount i)).map (i, ·)

theorem Game.mem_actionPairs (g : Game) (i a : Nat) :
    (i, a) ∈ g.actionPairs ↔ i < g.actions.length ∧ a < g.actionCount i := by
  simp [Game.actionPairs, List.mem_flatMap]

theorem Game.actionPairs_nodup (g : Game) : g.actionPairs.Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map (fun _ _ eq => congrArg Prod.snd eq), ?_⟩
  exact List.Pairwise.imp (fun {i j} unequal => List.disjoint_left.mpr fun p hi hj => unequal (by
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
    exact congrArg Prod.fst (ha.trans hb.symm))) List.nodup_range

def Game.actionWire (g : Game) (i a : Nat) : Nat := g.actionPairs.idxOf (i, a)

theorem Game.actionWire_lt (g : Game) {i a : Nat} (hi : i < g.actions.length) (ha : a < g.actionCount i) :
    g.actionWire i a < g.actionPairs.length := List.idxOf_lt_length_of_mem ((g.mem_actionPairs i a).mpr ⟨hi, ha⟩)

theorem Game.actionPair_at (g : Game) {i a : Nat} (hi : i < g.actions.length) (ha : a < g.actionCount i) :
    g.actionPairs[g.actionWire i a]? = some (i, a) := List.getElem?_idxOf ((g.mem_actionPairs i a).mpr ⟨hi, ha⟩)

/-- Split the circuit point into the rows expected by the game verifier. -/
def recoverRows (input : Game × List Rational) : Profile :=
  let (g, point) := input
  let pairs := g.actionPairs
  (List.range g.actions.length).map fun i =>
    (List.range (g.actionCount i)).map fun a => read point (pairs.idxOf (i, a))

@[simp] theorem recoverRows_length (g : Game) (point : List Rational) :
    (recoverRows (g, point)).length = g.actions.length := by
  simp only [recoverRows, List.length_map, List.length_range]

@[simp] theorem recoverRows_row_length (g : Game) (point : List Rational) {i : Nat} (hi : i < g.actions.length) :
    ((recoverRows (g, point)).row i).length = g.actionCount i := by
  simp only [recoverRows, Profile.row, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some, List.length_map, List.length_range]

theorem recoverRows_read (g : Game) (point : List Rational) {i a : Nat} (hi : i < g.actions.length)
    (ha : a < g.actionCount i) : (recoverRows (g, point)).prob i a = read point (g.actionWire i a) := by
  simp only [recoverRows, Profile.prob, Profile.row, probabilityAt, List.getElem?_map,
    List.getElem?_range hi, List.getElem?_range ha, Option.map_some, Option.getD_some, Game.actionWire]

theorem recoverRows_mem (g : Game) (point : List Rational) (width : point.length = g.actionPairs.length)
    {row : List Rational} (place : row ∈ recoverRows (g, point)) {q : Rational} (member : q ∈ row) : q ∈ point := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp place
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp member
  have inside : g.actionWire i a < point.length := width.symm ▸ g.actionWire_lt (List.mem_range.mp hi) (List.mem_range.mp ha)
  change read point (g.actionWire i a) ∈ point
  simpa only [RationalCircuit.read, List.getElem?_eq_getElem inside, Option.getD_some] using List.getElem_mem inside

ptime_compile recoverRows

end TFNP.Polymatrix
