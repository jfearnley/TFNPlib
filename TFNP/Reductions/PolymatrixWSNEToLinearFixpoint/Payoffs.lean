import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Coordinates
import TFNP.Data.Circuit.RationalTrace.Blocks
import TFNP.Data.Polymatrix.Size

/-!
# Affine pure-action payoffs

A contribution names a probability input and its payoff coefficient.
Every pure-action payoff is a sum of such contributions from the player's
incident interactions.
-/

namespace TFNP.Polymatrix

abbrev PayoffTerm := Rational × Nat

private def matrixTerms (coordinates : List (Nat × Nat)) (m : PayoffMatrix) (a player actions : Nat) :
    List PayoffTerm :=
  (List.range actions).map fun b => (m.entry a b, coordinates.idxOf (player, b))

private def Edge.payoffTerms (e : Edge) (g : Game) (coordinates : List (Nat × Nat)) (i a : Nat) :
    List PayoffTerm :=
  if i == e.left then matrixTerms coordinates e.leftPayoff a e.right (g.actionCount e.right)
  else if i == e.right then matrixTerms coordinates e.rightPayoff a e.left (g.actionCount e.left)
  else []

def Game.payoffTerms (g : Game) (coordinates : List (Nat × Nat)) (i a : Nat) : List PayoffTerm :=
  g.edges.flatMap (fun e => e.payoffTerms g coordinates i a)

theorem Game.payoffTerms_length_eq (g : Game) (coordinates : List (Nat × Nat)) (i a b : Nat) :
    (g.payoffTerms coordinates i a).length = (g.payoffTerms coordinates i b).length := by
  unfold Game.payoffTerms
  induction g.edges with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [ih]
    congr 1
    simp only [Edge.payoffTerms]
    split
    · simp only [matrixTerms, List.length_map]
    · split <;> simp only [matrixTerms, List.length_map]

theorem Game.payoffTerms_length_le (g : Game) (coordinates : List (Nat × Nat)) (i a : Nat) :
    (g.payoffTerms coordinates i a).length ≤ g.encodedSize ^ 2 := by
  have edgeBound (e : Edge) : (e.payoffTerms g coordinates i a).length ≤ g.encodedSize := by
    unfold Edge.payoffTerms
    split
    · simpa only [matrixTerms, List.length_map, List.length_range] using g.actionCount_le_size e.right
    · split
      · simpa only [matrixTerms, List.length_map, List.length_range] using g.actionCount_le_size e.left
      · exact Nat.zero_le _
  have bound (edges : List Edge) : (edges.flatMap (fun e => e.payoffTerms g coordinates i a)).length ≤
      edges.length * g.encodedSize := by
    induction edges with
    | nil => simp
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h := edgeBound e
      omega
  exact (bound g.edges).trans (by simpa only [pow_two] using Nat.mul_le_mul_right g.encodedSize g.edges_le_size)

def PayoffTerm.value (inputs : Nat → Rat) (term : PayoffTerm) : Rat := inputs term.2 * term.1.toRat

/-- Summing the affine contributions gives the ordinary game payoff. -/
theorem Game.payoffTerms_correct (g : Game) (coordinates : List (Nat × Nat)) (inputs : Nat → Rat) (i a : Nat) :
    ((g.payoffTerms coordinates i a).map (PayoffTerm.value inputs)).sum =
      g.actionPayoff (fun j b => inputs (coordinates.idxOf (j, b))) i a := by
  let p := fun j b => inputs (coordinates.idxOf (j, b))
  have edge (e : Edge) : ((e.payoffTerms g coordinates i a).map (PayoffTerm.value inputs)).sum =
      e.actionPayoff g p i a := by
    simp only [Edge.payoffTerms, Edge.actionPayoff]
    split
    · simp only [matrixTerms, PayoffMatrix.expected, List.map_map, Function.comp_def, PayoffTerm.value, p]
    · split
      · simp only [matrixTerms, PayoffMatrix.expected, List.map_map, Function.comp_def, PayoffTerm.value, p]
      · rfl
  simp only [Game.payoffTerms, Game.actionPayoff, List.map_flatMap]
  generalize g.edges = edges
  induction edges with
  | nil => rfl
  | cons e tail ih =>
    rw [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, edge e, ih]

def PayoffTerm.Ready (inputs : Nat) (term : PayoffTerm) : Prop := term.1.valid = true ∧ term.2 < inputs

private theorem matrixTerms_coeff_mem (g : Game) (coordinates : List (Nat × Nat)) (m : PayoffMatrix) (i j a : Nat)
    (valid : m.valid (g.actionCount i) (g.actionCount j) = true) (ha : a < g.actionCount i)
    {term : PayoffTerm} (member : term ∈ matrixTerms coordinates m a j (g.actionCount j)) : term.1 ∈ m.flatten := by
  simp only [PayoffMatrix.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
  have rowBound : a < m.length := valid.1.symm ▸ ha
  have row := valid.2 m[a] (List.getElem_mem rowBound)
  have colBound : b < m[a].length := row.1.symm ▸ List.mem_range.mp hb
  apply List.mem_flatten.mpr
  refine ⟨m[a], List.getElem_mem rowBound, ?_⟩
  simpa only [PayoffMatrix.entry, List.getElem?_eq_getElem rowBound, List.getElem?_eq_getElem colBound,
    Option.getD_some] using List.getElem_mem colBound

theorem Game.payoffTerms_coeff_le (g : Game) (coordinates : List (Nat × Nat)) (i a : Nat)
    (valid : g.valid = true) (ha : a < g.actionCount i) {term : PayoffTerm}
    (member : term ∈ g.payoffTerms coordinates i a) : term.1.encodedLength ≤ g.encodedSize := by
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true] at valid
  obtain ⟨e, he, occurs⟩ := List.mem_flatMap.mp member
  have good := valid.2 e he
  simp only [Edge.valid, Bool.and_eq_true, decide_eq_true_eq] at good
  apply g.payoffCoefficient_le_size e he
  simp only [Edge.payoffTerms, beq_iff_eq] at occurs
  split at occurs
  · rename_i eq
    subst i
    exact Or.inl (matrixTerms_coeff_mem g coordinates _ e.left e.right a good.1.2 ha occurs)
  · split at occurs
    · rename_i eq
      subst i
      exact Or.inr (matrixTerms_coeff_mem g coordinates _ e.right e.left a good.2 ha occurs)
    · simp at occurs

private theorem matrixTerms_ready (g : Game) (m : PayoffMatrix) (i j a : Nat)
    (valid : m.valid (g.actionCount i) (g.actionCount j) = true) (ha : a < g.actionCount i)
    (hj : j < g.actions.length) : ∀ term ∈ matrixTerms g.actionPairs m a j (g.actionCount j),
      term.Ready g.actionPairs.length := by
  simp only [PayoffMatrix.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
  intro term member
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp member
  have col := List.mem_range.mp hb
  have rowBound : a < m.length := valid.1.symm ▸ ha
  have row := valid.2 m[a] (List.getElem_mem rowBound)
  have colBound : b < m[a].length := row.1.symm ▸ col
  refine ⟨?_, g.actionWire_lt hj col⟩
  simpa only [PayoffMatrix.entry, List.getElem?_eq_getElem rowBound, List.getElem?_eq_getElem colBound,
    Option.getD_some] using row.2 m[a][b] (List.getElem_mem colBound)

theorem Game.payoffTerms_ready (g : Game) (i a : Nat) (valid : g.valid = true) (ha : a < g.actionCount i) :
    ∀ term ∈ g.payoffTerms g.actionPairs i a, term.Ready g.actionPairs.length := by
  simp only [Game.valid, Bool.and_eq_true, List.all_eq_true] at valid
  intro term member
  obtain ⟨e, he, occurs⟩ := List.mem_flatMap.mp member
  have good := valid.2 e he
  simp only [Edge.valid, Bool.and_eq_true, decide_eq_true_eq] at good
  simp only [Edge.payoffTerms, beq_iff_eq] at occurs
  split at occurs
  · rename_i eq
    subst i
    exact matrixTerms_ready g _ e.left e.right a good.1.2 ha good.1.1.1.2 term occurs
  · split at occurs
    · rename_i eq
      subst i
      exact matrixTerms_ready g _ e.right e.left a good.2 ha good.1.1.1.1 term occurs
    · simp at occurs

open RationalCircuit

private def scoreStart (fresh i : Nat) : Nat := fresh + 3 * i

private def accumulationPin (fresh initial count : Nat) : Nat :=
  if count == 0 then initial else scoreStart fresh count - 1

private def scoreRow (fresh initial : Nat) (terms : List PayoffTerm) (i : Nat) : List Gate :=
  let term := terms[i]?.getD (Rational.zero, 0)
  let next := scoreStart fresh i
  [.constant term.1, .mul next term.2, .add (accumulationPin fresh initial i) (next + 1)]

/-- Add each payoff contribution to the player's current weight on the action. -/
def scoreGates (fresh initial : Nat) (terms : List PayoffTerm) : List Gate :=
  (List.range terms.length).flatMap (scoreRow fresh initial terms)

def scorePin (fresh initial : Nat) (terms : List PayoffTerm) : Nat := accumulationPin fresh initial terms.length

theorem scorePin_eq (fresh initial : Nat) (terms : List PayoffTerm) :
    scorePin fresh initial terms =
      if 3 * terms.length == 0 then initial else fresh + 3 * terms.length - 1 := by
  simp [scorePin, accumulationPin, scoreStart]

theorem scoreGates_length (fresh initial : Nat) (terms : List PayoffTerm) :
    (scoreGates fresh initial terms).length = 3 * terms.length := by
  have count (indices : List Nat) : (indices.flatMap (scoreRow fresh initial terms)).length = 3 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons, scoreRow, List.length_append, List.length_cons, List.length_nil, ih, Nat.mul_succ]
      omega
  simp only [scoreGates, count, List.length_range]

theorem scoreGates_literal_member (fresh initial : Nat) (terms : List PayoffTerm) {q : Rational}
    (member : Gate.constant q ∈ scoreGates fresh initial terms) : ∃ term ∈ terms, q = term.1 := by
  obtain ⟨i, hi, occurs⟩ := List.mem_flatMap.mp member
  have pos := List.mem_range.mp hi
  refine ⟨terms[i], List.getElem_mem pos, ?_⟩
  simpa [scoreRow, List.getElem?_eq_getElem pos] using occurs

theorem scorePin_bound (fresh initial : Nat) (terms : List PayoffTerm) (ready : initial < fresh) :
    scorePin fresh initial terms < fresh + (scoreGates fresh initial terms).length := by
  rw [scoreGates_length]
  simp only [scorePin, accumulationPin, scoreStart, beq_iff_eq]
  split <;> omega

private theorem scoreRow_valid (ports fresh initial : Nat) (terms : List PayoffTerm) (i : Nat)
    (hi : i < terms.length) (initReady : initial < fresh) (ready : ∀ term ∈ terms, term.Ready fresh) :
    validGates ports (scoreStart fresh i) (scoreRow fresh initial terms i) = true := by
  have facts := ready terms[i] (List.getElem_mem hi)
  have carry : accumulationPin fresh initial i < scoreStart fresh i + 2 := by
    simp only [accumulationPin, scoreStart, beq_iff_eq]
    split <;> omega
  have input : terms[i].2 < scoreStart fresh i + 1 := by
    have h := facts.2
    unfold scoreStart
    omega
  simp only [scoreRow, List.getElem?_eq_getElem hi, Option.getD_some, validGates, Gate.ready, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨facts.1, ⟨⟨by omega, input⟩, ⟨⟨by simpa only [Nat.add_assoc] using carry, by omega⟩, True.intro⟩⟩⟩

theorem scoreGates_valid (ports fresh initial : Nat) (terms : List PayoffTerm) (initReady : initial < fresh)
    (ready : ∀ term ∈ terms, term.Ready fresh) : validGates ports fresh (scoreGates fresh initial terms) = true := by
  have rows := validGates_rangeBlocks (ports := ports) (base := fresh) (stride := 3) (first := 0)
    (count := terms.length) (blocks := scoreRow fresh initial terms) (fun _ => rfl) (by
      intro i hi
      have within : i < terms.length := by simpa only [Nat.zero_add] using (List.mem_range'_1.mp hi).2
      exact scoreRow_valid ports fresh initial terms i within initReady ready)
  simpa only [scoreGates, Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using rows

private theorem scoreRow_evaluated (ports values : Nat → Rat) (fresh initial : Nat) (terms : List PayoffTerm)
    (evaluated : Evaluated ports values fresh (scoreGates fresh initial terms)) :
    ∀ i < terms.length, Evaluated ports values (scoreStart fresh i) (scoreRow fresh initial terms i) := by
  have ready : Evaluated ports values (fresh + 3 * 0)
      ((List.range' 0 terms.length).flatMap (scoreRow fresh initial terms)) := by
    simpa only [scoreGates, Nat.mul_zero, Nat.add_zero, List.range_eq_range'] using evaluated
  intro i hi
  exact Evaluated.rangeBlocks (blocks := scoreRow fresh initial terms) (stride := 3) (fun _ => rfl) ready i
    (List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hi⟩)

/-- The score wire holds the weight on this action plus its pure-action payoff. -/
theorem scoreGates_correct (ports values : Nat → Rat) (fresh initial : Nat) (terms : List PayoffTerm)
    (h : Evaluated ports values fresh (scoreGates fresh initial terms)) :
    values (scorePin fresh initial terms) = values initial + (terms.map (PayoffTerm.value values)).sum := by
  have rows := scoreRow_evaluated ports values fresh initial terms h
  have totalAt (k : Nat) (inside : k ≤ terms.length) : values (accumulationPin fresh initial k) =
      values initial + ((terms.map (PayoffTerm.value values)).take k).sum := by
    induction k with
    | zero => simp [accumulationPin]
    | succ k ih =>
      have hk : k < terms.length := by omega
      let start := scoreStart fresh k
      have r := rows k hk
      have literal : values start = terms[k].1.toRat := by
        simpa only [Nat.add_zero, scoreRow, List.getElem_cons_zero, Gate.eval,
          List.getElem?_eq_getElem hk, Option.getD_some] using r 0 (by simp [scoreRow])
      have product : values (start + 1) = values start * values terms[k].2 := by
        simpa only [scoreRow, List.getElem_cons_succ, List.getElem_cons_zero, Gate.eval,
          List.getElem?_eq_getElem hk, Option.getD_some] using r 1 (by simp [scoreRow])
      have added : values (start + 2) = values (accumulationPin fresh initial k) + values (start + 1) :=
        r 2 (by simp [scoreRow])
      have carry : accumulationPin fresh initial (k + 1) = start + 2 := by
        simp only [accumulationPin, scoreStart, Nat.mul_succ, start, Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte]
        omega
      have index : k < (terms.map (PayoffTerm.value values)).length := by simpa only [List.length_map] using hk
      rw [carry, added, product, literal, mul_comm, ih (by omega), List.sum_take_succ _ k index,
        List.getElem_map, PayoffTerm.value, add_assoc]
  have final := totalAt terms.length (Nat.le_refl _)
  have limit : (terms.map (PayoffTerm.value values)).length ≤ terms.length := by simp only [List.length_map, Nat.le_refl]
  simpa only [scorePin, List.take_of_length_le limit] using final

/-- The left input to every multiplication is its coefficient literal. -/
theorem scoreGates_mul_literal (fresh initial : Nat) (terms : List PayoffTerm) {a b : Nat}
    (member : Gate.mul a b ∈ scoreGates fresh initial terms) :
    ∃ q : Rational, fresh ≤ a ∧ (scoreGates fresh initial terms)[a - fresh]? = some (.constant q) := by
  obtain ⟨i, hi, occurs⟩ := List.mem_flatMap.mp member
  have index := List.mem_range.mp hi
  have address : a = scoreStart fresh i := by
    have eq : a = scoreStart fresh i ∧ b = (terms[i]?.getD (Rational.zero, 0)).2 := by
      simpa [scoreRow] using occurs
    exact eq.1
  have start : fresh ≤ a := by rw [address]; unfold scoreStart; omega
  have indexEq : a - fresh = 3 * i + 0 := by rw [address]; simp [scoreStart]
  refine ⟨(terms[i]?.getD (Rational.zero, 0)).1, start, ?_⟩
  rw [indexEq, scoreGates, List.range_eq_range',
    rangeBlocks_read (blocks := scoreRow fresh initial terms) (stride := 3) (fun _ => rfl)
      0 terms.length i 0 index (by decide), Nat.zero_add]
  rfl

ptime_compile Game.payoffTerms
ptime_compile scoreGates

end TFNP.Polymatrix
