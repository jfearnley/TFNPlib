import TFNP.Problems.RestrictedPolymatrixWSNE

/-!
# Restricted polymatrix well-supported equilibrium with integer payoffs

Every player has two actions. Each nonzero directed payoff matrix is
diagonal or antidiagonal with entries in {0,1,2}. The supplied coloring
is a bipartition, and both directed degrees are at most two.

Store each ordered pair with a nonzero matrix once, with its recipient
as the left endpoint. Reciprocal matrices use two records. An answer
stores the probability of action one for each player.

## References

Batziou, Fearnley, Ghosh and Savani, Definition 5.1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.RePolymatrix

open PTime.Encoding PTime.TM Polymatrix
open RestrictedPolymatrixWSNE (GameData matrixProfileEncoding checkBudget)

def two : Rational := ⟨2, 1⟩

def AllowedMatrix (m : Matrix₂) : Prop :=
  (∀ a b, m.entry a b = Rational.zero ∨ m.entry a b = Rational.one ∨ m.entry a b = two) ∧
    ((m.zeroOne = Rational.zero ∧ m.oneZero = Rational.zero) ∨
      (m.zeroZero = Rational.zero ∧ m.oneOne = Rational.zero)) ∧ m ≠ Matrix₂.zero

def arc (e : Edge₂) : Nat × Nat := (e.left, e.right)
def inDegree (g : TwoActionGame) (i : Nat) : Nat := g.edges.countP (·.left == i)
def outDegree (g : TwoActionGame) (i : Nat) : Nat := g.edges.countP (·.right == i)

def WellFormed (x : GameData) : Prop :=
  x.colors.length = x.game.players.length ∧
    (∀ e ∈ x.game.edges, e.validColors x.game.players.length x.colors = true ∧
      AllowedMatrix e.leftPayoff ∧ e.rightPayoff = Matrix₂.zero) ∧
    (x.game.edges.map arc).Nodup ∧
    ∀ i < x.game.players.length, inDegree x.game i ≤ 2 ∧ outDegree x.game i ≤ 2

abbrev Instance := {x : GameData // WellFormed x}
abbrev Answer := List Rational

private def incomingTerm (p : Answer) (i : Nat) (e : Edge₂) : Option Interaction :=
  if e.left == i then some (e.leftPayoff, probabilityAt p e.right) else none

/-- Only incoming arcs contribute to a player's payoff. -/
def incoming (g : TwoActionGame) (p : Answer) (i : Nat) : List Interaction :=
  g.edges.filterMap (incomingTerm p i)

def checkProfile (ε : Rational) (g : TwoActionGame) (p : Answer) : Bool :=
  ε.valid && p.length == g.players.length && p.all Rational.probability &&
    g.edges.all Edge₂.validPayoffs &&
    (List.range g.players.length).all (fun i =>
      checkSupport (ε, probabilityAt p i, incoming g p i))

def checkCanonical (ε : Rational) (x : GameData) (p : Answer) : Bool :=
  checkBudget x p && checkProfile ε x.game p

def check (ε : Rational) (x : GameData) (p : Answer) : Bool :=
  checkCanonical ε.normalize x p

def IsSolution (ε : Rational) (x : Instance) (p : Answer) : Prop := check ε x.val p = true

@[instance_reducible] def instanceEncoding : BinaryEncoding Instance :=
  restrictedEncoding GameData.binaryEncoding _

/-! ## Correctness of the profile check -/

private theorem incoming_size (g : TwoActionGame) (p : Answer) (i : Nat) :
    (incoming g p i).length = inDegree g i := by
  unfold incoming inDegree
  induction g.edges with
  | nil => rfl
  | cons e es ih =>
    by_cases receives : e.left = i
    · have step : incomingTerm p i e = some (e.leftPayoff, probabilityAt p e.right) := by
        simp [incomingTerm, receives]
      rw [List.filterMap_cons_some step, List.length_cons, ih,
        List.countP_cons_of_pos (p := fun e : Edge₂ => e.left == i) (beq_iff_eq.mpr receives)]
    · have step : incomingTerm p i e = none := by simp [incomingTerm, receives]
      rw [List.filterMap_cons_none step, ih,
        List.countP_cons_of_neg (p := fun e : Edge₂ => e.left == i) (fun h => receives (beq_iff_eq.mp h))]

private theorem incoming_gain (g : TwoActionGame) (p : Answer) (i : Nat)
    (outgoing : ∀ e ∈ g.edges, e.rightPayoff = Matrix₂.zero) :
    ((incoming g p i).map (fun item => item.1.gain item.2.toRat)).sum =
      g.gain (fun j => (probabilityAt p j).toRat) i := by
  unfold incoming TwoActionGame.gain
  generalize g.edges = edges at outgoing ⊢
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have zero := outgoing e (List.mem_cons_self ..)
    have tail := ih (fun edge h => outgoing edge (List.mem_cons_of_mem _ h))
    by_cases left : e.left = i
    · have step : incomingTerm p i e = some (e.leftPayoff, probabilityAt p e.right) := by
        simp [incomingTerm, left]
      rw [List.filterMap_cons_some step, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, tail]
      simp [Edge₂.gain, ← left]
    · have step : incomingTerm p i e = none := by simp [incomingTerm, left]
      rw [List.filterMap_cons_none step, List.map_cons, List.sum_cons, tail]
      simp [Edge₂.gain, Ne.symm left, zero, Matrix₂.zero_gain]

private theorem incoming_positive (g : TwoActionGame) (p : Answer) (i : Nat)
    (probabilities : ∀ q ∈ p, Rational.probability q = true)
    (payoffs : ∀ e ∈ g.edges, e.validPayoffs = true) :
    ∀ item ∈ incoming g p i, item.1.positive ∧ 0 < item.2.denominator := by
  intro item member
  obtain ⟨e, belongs, occurs⟩ := List.mem_filterMap.mp member
  change (if e.left == i then some (e.leftPayoff, probabilityAt p e.right) else none) = some item at occurs
  split at occurs
  · obtain rfl := Option.some.inj occurs
    exact ⟨e.leftPayoff.positive_of_valid (Bool.and_eq_true_iff.mp (payoffs e belongs)).1,
      (probabilityAt_unit p probabilities e.right).1⟩
  · contradiction

theorem checkProfile_iff (ε : Rational) (x : Instance) (p : Answer) :
    checkProfile ε x.val.game p = true ↔ ε.valid = true ∧
      p.length = x.val.game.players.length ∧ (∀ q ∈ p, Rational.probability q = true) ∧
      (∀ e ∈ x.val.game.edges, e.validPayoffs = true) ∧
      ∀ i < x.val.game.players.length, WellSupported ε.toRat (probabilityAt p i).toRat
        (x.val.game.gain (fun j => (probabilityAt p j).toRat) i) := by
  simp only [checkProfile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨tol, width⟩, probabilities⟩, payoffs⟩, supported⟩
    refine ⟨tol, width, probabilities, payoffs, ?_⟩
    intro i hi
    have den := ((Rational.valid_iff ε).mp tol).1
    have valid := probabilityAt_unit p probabilities i
    have supportedAt := supported i hi
    change checkDegreeThree ε (probabilityAt p i) (incoming x.val.game p i) = true at supportedAt
    have length := checkDegreeThree_degree _ _ _ supportedAt
    have h := (checkDegreeThree_correct _ length den valid.1 valid.2
      (incoming_positive _ _ _ probabilities payoffs)).mp supportedAt
    rwa [incoming_gain _ _ _ (fun e he => (x.property.2.1 e he).2.2)] at h
  · rintro ⟨tol, width, probabilities, payoffs, supported⟩
    refine ⟨⟨⟨⟨tol, width⟩, probabilities⟩, payoffs⟩, ?_⟩
    intro i hi
    have den := ((Rational.valid_iff ε).mp tol).1
    have valid := probabilityAt_unit p probabilities i
    have length : (incoming x.val.game p i).length ≤ 3 := by
      rw [incoming_size]
      exact ((x.property.2.2.2 i hi).1).trans (by decide)
    apply (checkDegreeThree_correct _ length den valid.1 valid.2
      (incoming_positive _ _ _ probabilities payoffs)).mpr
    rw [incoming_gain _ _ _ (fun e he => (x.property.2.1 e he).2.2)]
    exact supported i hi

def problem (ε : Rational) : Problem where
  Instance := Instance
  Answer := Answer
  encoding := instanceEncoding
  answerEncoding := matrixProfileEncoding
  IsSolution := IsSolution ε
  answerBound := (RestrictedPolymatrixWSNE.problem ε).answerBound
  answer_length_le x p accepted := by
    have facts : (checkBudget x.val p && checkProfile ε.normalize x.val.game p) = true := accepted
    have profile := (checkProfile_iff ε.normalize x p).mp (Bool.and_eq_true_iff.mp facts).2
    exact RestrictedPolymatrixWSNE.profile_length_le x.val p profile.2.1
      (Bool.and_eq_true_iff.mp facts).1

end TFNP.RePolymatrix
