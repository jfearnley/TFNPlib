import TFNP.Data.Polymatrix
import TFNP.Data.Polymatrix.TwoAction.Payoffs

/-!
# Embedding two-action polymatrix games

The embedding keeps the players and interactions and writes each matrix as
two rows. For legal action profiles, it preserves every pure payoff and
therefore preserves normalization.
-/

namespace TFNP.Polymatrix

def Matrix₂.toPayoffMatrix (m : Matrix₂) : PayoffMatrix :=
  [[m.zeroZero, m.zeroOne], [m.oneZero, m.oneOne]]

def Edge₂.toEdge (e : Edge₂) : Edge :=
  ⟨e.left, e.right, e.leftPayoff.toPayoffMatrix, e.rightPayoff.toPayoffMatrix⟩

def TwoActionGame.toGame (g : TwoActionGame) : Game :=
  ⟨g.players.map (fun _ => [(), ()]), g.edges.map Edge₂.toEdge⟩

@[simp] theorem TwoActionGame.toGame_players (g : TwoActionGame) :
    g.toGame.actions.length = g.players.length := List.length_map ..

@[simp] theorem TwoActionGame.toGame_actionCount (g : TwoActionGame) {i : Nat} (hi : i < g.players.length) :
    g.toGame.actionCount i = 2 := by
  simp only [toGame, Game.actionCount, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some, List.length_cons, List.length_nil]

private theorem matrix_valid (m : Matrix₂) (h : m.valid = true) : m.toPayoffMatrix.valid 2 2 = true := by
  simpa [Matrix₂.toPayoffMatrix, PayoffMatrix.valid, Matrix₂.valid, Bool.and_assoc] using h

theorem TwoActionGame.toGame_valid (g : TwoActionGame) (bounds : g.EndpointsInBounds)
    (loopless : ∀ e ∈ g.edges, e.left ≠ e.right)
    (payoffs : g.edges.all Edge₂.validPayoffs = true) : g.toGame.valid = true := by
  simp only [List.all_eq_true] at payoffs
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro acts member
    change acts ∈ g.players.map (fun _ => [(), ()]) at member
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    decide
  · intro edge member
    change edge ∈ g.edges.map Edge₂.toEdge at member
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp member
    obtain ⟨left, right⟩ := bounds e he
    have payoffOk := payoffs e he
    simp only [Edge₂.validPayoffs, Bool.and_eq_true] at payoffOk
    simp only [Edge.valid, Edge₂.toEdge, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, toGame_players,
      toGame_actionCount _ left, toGame_actionCount _ right]
    exact ⟨⟨⟨⟨left, right⟩, loopless e he⟩, matrix_valid _ payoffOk.1⟩, matrix_valid _ payoffOk.2⟩

private theorem matrix_entry (m : Matrix₂) (a b : Bool) :
    m.toPayoffMatrix.entry a.toNat b.toNat = m.entry a b := by cases a <;> cases b <;> rfl

private theorem bit_action {a : Nat} (hi : a < 2) : (a == 1).toNat = a := by
  have cases : a = 0 ∨ a = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem TwoActionGame.toGame_legal (g : TwoActionGame) (a : Nat → Bool) :
    g.toGame.Legal (fun i => (a i).toNat) := by
  intro i hi
  rw [toGame_players] at hi
  rw [toGame_actionCount _ hi]
  change (a i).toNat < 2
  cases a i <;> decide

theorem TwoActionGame.toGame_purePayoff (g : TwoActionGame) (bounds : g.EndpointsInBounds)
    (a : Nat → Nat) (legal : g.toGame.Legal a) {i : Nat} (hi : i < g.players.length) :
    g.toGame.purePayoff a i = g.payoff (fun j => a j == 1) i := by
  simp only [Game.purePayoff, TwoActionGame.payoff, toGame, List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨left, right⟩ := bounds e he
  have bit (j : Nat) (hj : j < g.players.length) : (a j == 1).toNat = a j := by
    have upper := legal j (by simpa using hj)
    rw [toGame_actionCount _ hj] at upper
    exact bit_action upper
  have entry (m : Matrix₂) (j : Nat) (hj : j < g.players.length) :
      m.toPayoffMatrix.entry (a i) (a j) = m.entry (a i == 1) (a j == 1) := by
    simpa only [bit i hi, bit j hj] using matrix_entry m (a i == 1) (a j == 1)
  simp only [Edge.purePayoff, Edge₂.toEdge, Edge₂.payoff, entry _ _ left, entry _ _ right]

theorem TwoActionGame.toGame_normalized (g : TwoActionGame) (bounds : g.EndpointsInBounds)
    (normalized : g.Normalized) : g.toGame.Normalized := by
  intro i hi
  rw [toGame_players] at hi
  obtain ⟨bounded, zero, upper⟩ := normalized i hi
  have ofBool (a : Nat → Bool) : g.toGame.purePayoff (fun j => (a j).toNat) i = g.payoff a i := by
    rw [g.toGame_purePayoff bounds _ (g.toGame_legal a) hi]
    congr 1
    funext j
    cases a j <;> rfl
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · rw [g.toGame_purePayoff bounds a ha hi]
    exact bounded _
  · obtain ⟨a, hz⟩ := zero
    exact ⟨_, g.toGame_legal a, (ofBool a).trans hz⟩
  rcases upper with ⟨a, h⟩ | constant
  · exact Or.inl ⟨_, g.toGame_legal a, (ofBool a).trans h⟩
  · exact Or.inr fun a ha => (g.toGame_purePayoff bounds a ha hi).trans (constant _)

/-- Extend the weight on action one to the two weights of a mixed strategy. -/
def twoActionMix (p : Nat → Rat) (i a : Nat) : Rat :=
  if a == 0 then 1 - p i else if a == 1 then p i else 0

@[simp] theorem twoActionMix_zero (p : Nat → Rat) (i : Nat) : twoActionMix p i 0 = 1 - p i := rfl
@[simp] theorem twoActionMix_one (p : Nat → Rat) (i : Nat) : twoActionMix p i 1 = p i := rfl

private theorem matrix_expected (m : Matrix₂) (a : Bool) (p : Nat → Rat) (j : Nat) :
    m.toPayoffMatrix.expected a.toNat 2 (twoActionMix p j) = m.expected a (p j) := by
  have indices : List.range 2 = [0, 1] := rfl
  simp only [PayoffMatrix.expected, indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    twoActionMix_zero, twoActionMix_one, Matrix₂.expected]
  rw [show (0 : Nat) = false.toNat from rfl, show (1 : Nat) = true.toNat from rfl, matrix_entry, matrix_entry]

theorem TwoActionGame.toGame_gain (g : TwoActionGame) (bounds : g.EndpointsInBounds)
    (p : Nat → Rat) (i : Nat) :
    g.toGame.actionPayoff (twoActionMix p) i 1 - g.toGame.actionPayoff (twoActionMix p) i 0 = g.gain p i := by
  have localGain (e : Edge₂) (he : e ∈ g.edges) :
      e.toEdge.actionPayoff g.toGame (twoActionMix p) i 1 -
        e.toEdge.actionPayoff g.toGame (twoActionMix p) i 0 = e.gain p i := by
    obtain ⟨left, right⟩ := bounds e he
    simp only [Edge.actionPayoff, Edge₂.toEdge, toGame_actionCount _ left, toGame_actionCount _ right,
      Edge₂.gain]
    by_cases l : (i == e.left) = true
    · simp only [l, ↓reduceIte, Matrix₂.gain]
      exact congrArg₂ (· - ·) (matrix_expected _ true p _) (matrix_expected _ false p _)
    · by_cases r : (i == e.right) = true
      · simp only [l, r, ↓reduceIte, Matrix₂.gain]
        exact congrArg₂ (· - ·) (matrix_expected _ true p _) (matrix_expected _ false p _)
      · simp [l, r]
  let right := fun e : Edge₂ => e.toEdge.actionPayoff g.toGame (twoActionMix p) i 1
  let left := fun e : Edge₂ => e.toEdge.actionPayoff g.toGame (twoActionMix p) i 0
  change ((g.edges.map Edge₂.toEdge).map _).sum - ((g.edges.map Edge₂.toEdge).map _).sum = _
  simp only [TwoActionGame.gain, List.map_map, Function.comp_def]
  change (g.edges.map right).sum - (g.edges.map left).sum = (g.edges.map (fun e => e.gain p i)).sum
  generalize g.edges = edges at localGain ⊢
  induction edges with
  | nil => simp
  | cons e tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← localGain e (List.mem_cons_self ..), ← ih (fun e he => localGain e (List.mem_cons_of_mem _ he))]
    change right e + (tail.map right).sum - (left e + (tail.map left).sum) =
      right e - left e + ((tail.map right).sum - (tail.map left).sum)
    exact add_sub_add_comm ..

theorem TwoActionGame.toGame_support (g : TwoActionGame) (bounds : g.EndpointsInBounds)
    (ε : Rat) (p : Nat → Rat) (supported : g.toGame.WellSupported ε (twoActionMix p)) :
    ∀ i < g.players.length, WellSupported ε (p i) (g.gain p i) := by
  intro i hi
  have h : i < g.toGame.actions.length := by simpa using hi
  have first : 0 < g.toGame.actionCount i := by rw [toGame_actionCount _ hi]; decide
  have second : 1 < g.toGame.actionCount i := by rw [toGame_actionCount _ hi]; decide
  have gain := g.toGame_gain bounds p i
  constructor
  · intro positive
    have bound := supported i h 1 second 0 first (by simpa only [twoActionMix_one] using positive)
    rwa [← gain, neg_sub]
  · intro belowOne
    have bound := supported i h 0 first 1 second (by simpa only [twoActionMix_zero, sub_pos] using belowOne)
    rwa [← gain]

end TFNP.Polymatrix
