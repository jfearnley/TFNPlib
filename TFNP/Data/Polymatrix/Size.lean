import TFNP.Data.Circuit.Boolean
import TFNP.Data.RationalSize
import TFNP.Data.Polymatrix
import TFNP.Data.Polymatrix.TwoAction.Embedding

/-!
# Encoded size of finite polymatrix games

Count constructor headers and rational fields directly. The profile
checker uses this size without allocating a serialized copy of the game.
-/

namespace TFNP.Polymatrix

open PTime.Encoding

ptime_encoding probabilityRowEncoding : List Rational
ptime_encoding probabilityProfileEncoding : List (List Rational)
ptime_encoding actionListsEncoding : List (List Unit)
ptime_encoding interactionsEncoding : List Edge

def listSize (size : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => 3 + size x + listSize size xs

theorem length_le_listSize (size : α → Nat) (xs : List α) : xs.length ≤ listSize size xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [listSize, List.length_cons]
    omega

theorem listSize_le (size : α → Nat) (xs : List α) (cap : Nat) (h : ∀ x ∈ xs, size x ≤ cap) :
    listSize size xs ≤ 1 + xs.length * (3 + cap) := by
  induction xs with
  | nil => simp [listSize]
  | cons x xs ih =>
    have hx := h x (List.mem_cons_self ..)
    have rest := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [listSize, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

def probabilityRowSize (xs : List Rational) : Nat := listSize Rational.encodedLength xs

theorem probabilityRowSize_eq (xs : List Rational) :
    probabilityRowSize xs = (probabilityRowEncoding.encode xs).length := by
  induction xs with
  | nil =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | cons v vs ih =>
    change 3 + v.encodedLength + probabilityRowSize vs =
      (constructor 1 (Rational.binaryEncoding.encode v ++ (probabilityRowEncoding.encode vs ++ []))).length
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      Rational.encodedLength_eq, ih]
    omega

def probabilityProfileSize (rows : List (List Rational)) : Nat := listSize probabilityRowSize rows

theorem probabilityProfileSize_eq (rows : List (List Rational)) :
    probabilityProfileSize rows = (probabilityProfileEncoding.encode rows).length := by
  induction rows with
  | nil =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | cons row rows ih =>
    change 3 + probabilityRowSize row + probabilityProfileSize rows =
      (constructor 1 (probabilityRowEncoding.encode row ++ (probabilityProfileEncoding.encode rows ++ []))).length
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      probabilityRowSize_eq, ih]
    omega

private def actionsSize (actions : List (List Unit)) : Nat := listSize (fun row => 4 * row.length + 1) actions

private theorem actionsSize_eq (actions : List (List Unit)) :
    actionsSize actions = (actionListsEncoding.encode actions).length := by
  induction actions with
  | nil =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | cons row rows ih =>
    change 3 + (4 * row.length + 1) + actionsSize rows =
      (constructor 1 (unitPortsEncoding.encode row ++ (actionListsEncoding.encode rows ++ []))).length
    rw [BooleanCircuit.unitList_encode, ← BooleanCircuit.encodeUnitList_length]
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil, ih]
    omega

private def edgeSize (e : Edge) : Nat :=
  3 + 2 * Rational.bitCount e.left + 2 * Rational.bitCount e.right +
    probabilityProfileSize e.leftPayoff + probabilityProfileSize e.rightPayoff

private theorem edgeSize_eq (e : Edge) : edgeSize e = (Edge.binaryEncoding.encode e).length := by
  rcases e with ⟨l, r, a, b⟩
  change 3 + 2 * Rational.bitCount l + 2 * Rational.bitCount r + probabilityProfileSize a + probabilityProfileSize b =
    (constructor 0 (encodeNat l ++ (encodeNat r ++
      (probabilityProfileEncoding.encode a ++ (probabilityProfileEncoding.encode b ++ []))))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    Rational.bitCount_eq, encodeNat_length, probabilityProfileSize_eq]
  omega

private def interactionsSize (edges : List Edge) : Nat := listSize edgeSize edges

private theorem interactionsSize_eq (edges : List Edge) :
    interactionsSize edges = (interactionsEncoding.encode edges).length := by
  induction edges with
  | nil =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | cons edge edges ih =>
    change 3 + edgeSize edge + interactionsSize edges =
      (constructor 1 (Edge.binaryEncoding.encode edge ++ (interactionsEncoding.encode edges ++ []))).length
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil, edgeSize_eq, ih]
    omega

def Game.encodedSize (g : Game) : Nat := 1 + actionsSize g.actions + interactionsSize g.edges

theorem Game.encodedSize_eq (g : Game) : g.encodedSize = (Game.binaryEncoding.encode g).length := by
  rcases g with ⟨actions, edges⟩
  change 1 + actionsSize actions + interactionsSize edges =
    (constructor 0 (actionListsEncoding.encode actions ++ (interactionsEncoding.encode edges ++ []))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    actionsSize_eq, interactionsSize_eq]
  omega

private theorem fieldSize_le_listSize (size : α → Nat) (xs : List α) {x : α} (h : x ∈ xs) :
    size x ≤ listSize size xs := by
  induction xs with
  | nil => simp at h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with rfl | later
    · simp only [listSize]; omega
    · exact (ih later).trans (Nat.le_add_left _ _)

theorem Game.edges_le_size (g : Game) : g.edges.length ≤ g.encodedSize :=
  (length_le_listSize edgeSize g.edges).trans (Nat.le_add_left _ _)

theorem Game.payoffCoefficient_le_size (g : Game) (e : Edge) (member : e ∈ g.edges) (q : Rational)
    (occurs : q ∈ e.leftPayoff.flatten ∨ q ∈ e.rightPayoff.flatten) : q.encodedLength ≤ g.encodedSize := by
  have matrixSize (matrix : PayoffMatrix) (h : q ∈ matrix.flatten) : q.encodedLength ≤ probabilityProfileSize matrix := by
    obtain ⟨row, placed, present⟩ := List.mem_flatten.mp h
    exact (fieldSize_le_listSize Rational.encodedLength row present).trans
      (fieldSize_le_listSize probabilityRowSize matrix placed)
  have inside : edgeSize e ≤ g.encodedSize := (fieldSize_le_listSize edgeSize g.edges member).trans (Nat.le_add_left _ _)
  apply Nat.le_trans _ inside
  rcases occurs with left | right
  · have h := matrixSize e.leftPayoff left
    unfold edgeSize
    omega
  · have h := matrixSize e.rightPayoff right
    unfold edgeSize
    omega

private theorem players_le_actionsSize (actions : List (List Unit)) : actions.length ≤ actionsSize actions := by
  induction actions with
  | nil => decide
  | cons row rows ih =>
    change rows.length + 1 ≤ 3 + (4 * row.length + 1) + actionsSize rows
    omega

private theorem actionCount_le_actionsSize (actions : List (List Unit)) (i : Nat) :
    (actions[i]?.getD []).length ≤ actionsSize actions := by
  induction actions generalizing i with
  | nil => simp [actionsSize, listSize]
  | cons row rows ih =>
    cases i with
    | zero =>
      change row.length ≤ 3 + (4 * row.length + 1) + actionsSize rows
      omega
    | succ i =>
      change (rows[i]?.getD []).length ≤ 3 + (4 * row.length + 1) + actionsSize rows
      exact (ih i).trans (Nat.le_add_left ..)

theorem Game.players_le_size (g : Game) : g.actions.length ≤ g.encodedSize :=
  (players_le_actionsSize g.actions).trans (by unfold Game.encodedSize; omega)

theorem Game.actionCount_le_size (g : Game) (i : Nat) : g.actionCount i ≤ g.encodedSize :=
  (actionCount_le_actionsSize g.actions i).trans (by unfold Game.encodedSize; omega)

private theorem matrix₂_size (m : Matrix₂) : probabilityProfileSize m.toPayoffMatrix =
    20 + (Matrix₂.binaryEncoding.encode m).length := by
  rcases m with ⟨a, b, c, d⟩
  have fields : (Matrix₂.binaryEncoding.encode ⟨a, b, c, d⟩).length =
      1 + a.encodedLength + b.encodedLength + c.encodedLength + d.encodedLength := by
    change (constructor 0 (Rational.binaryEncoding.encode a ++ (Rational.binaryEncoding.encode b ++
      (Rational.binaryEncoding.encode c ++ (Rational.binaryEncoding.encode d ++ []))))).length = _
    simp only [Rational.encodedLength_eq, constructor, encodeNat_zero, List.length_append, List.length_cons,
      List.length_nil]
    omega
  simp only [Matrix₂.toPayoffMatrix, probabilityProfileSize, probabilityRowSize, listSize, fields]
  omega

private theorem edge₂_size (e : Edge₂) : edgeSize e.toEdge = 40 + (Edge₂.binaryEncoding.encode e).length := by
  rcases e with ⟨l, r, a, b⟩
  change 3 + 2 * Rational.bitCount l + 2 * Rational.bitCount r + probabilityProfileSize a.toPayoffMatrix +
    probabilityProfileSize b.toPayoffMatrix =
      40 + (constructor 0 (encodeNat l ++ (encodeNat r ++ (Matrix₂.binaryEncoding.encode a ++
        (Matrix₂.binaryEncoding.encode b ++ []))))).length
  simp only [matrix₂_size, Rational.bitCount_eq, encodeNat_length, constructor, encodeNat_zero,
    List.length_append, List.length_cons, List.length_nil]
  omega

/-- Converting a two-action game adds a fixed number of headers per player and edge. -/
theorem TwoActionGame.toGame_encodedSize (g : TwoActionGame) :
    g.toGame.encodedSize = 2 + 12 * g.players.length +
      listSize (fun e : Edge₂ => (Edge₂.binaryEncoding.encode e).length) g.edges + 40 * g.edges.length := by
  have actions (players : List Unit) : actionsSize (players.map fun _ => [(), ()]) = 1 + 12 * players.length := by
    induction players with
    | nil => rfl
    | cons a as ih =>
      change 12 + actionsSize (as.map fun _ => [(), ()]) = 1 + 12 * (as.length + 1)
      omega
  have edges (es : List Edge₂) : interactionsSize (es.map Edge₂.toEdge) =
      listSize (fun e : Edge₂ => (Edge₂.binaryEncoding.encode e).length) es + 40 * es.length := by
    induction es with
    | nil => rfl
    | cons e rest ih =>
      change 3 + edgeSize e.toEdge + interactionsSize (rest.map Edge₂.toEdge) =
        3 + (Edge₂.binaryEncoding.encode e).length + _ + 40 * (rest.length + 1)
      rw [edge₂_size, ih]
      omega
  unfold TwoActionGame.toGame Game.encodedSize
  rw [actions, edges]
  omega

end TFNP.Polymatrix
