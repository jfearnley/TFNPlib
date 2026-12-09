import TFNP.Data.Polymatrix.TwoAction.Profiles
import TFNP.Problems.RestrictedPolymatrixWSNE.ThreeNeighborSupport

/-!
# Checking rational two-action profiles

Each player has a single rational probability of playing action one.
At each player, the checker adds the gain from the incident edges and
checks the support inequalities against the requested error.
-/

namespace TFNP.Polymatrix

def checkProfile (ε : TFNP.Rational) (g : TwoActionGame) (profile : List TFNP.Rational) : Bool :=
  ε.valid && profile.length == g.players.length && profile.all Rational.probability &&
    g.edges.all Edge₂.validPayoffs &&
    (List.range g.players.length).all (fun i =>
      checkDegreeThree ε (probabilityAt profile i) (g.interactions profile i))

private theorem validInteractions (g : TwoActionGame) (profile : List TFNP.Rational) (i : Nat)
    (hp : ∀ q ∈ profile, Rational.probability q = true)
    (hg : ∀ edge ∈ g.edges, edge.validPayoffs = true) :
    ∀ item ∈ g.interactions profile i, item.1.positive ∧ 0 < item.2.denominator := by
  intro item member
  obtain ⟨edge, he, selects⟩ := List.mem_filterMap.mp member
  have payoff := hg edge he
  simp only [Edge₂.validPayoffs, Bool.and_eq_true] at payoff
  change (if i == edge.left then some (edge.leftPayoff, probabilityAt profile edge.right)
    else if i == edge.right then some (edge.rightPayoff, probabilityAt profile edge.left)
    else none) = some item at selects
  split at selects
  · obtain rfl := Option.some.inj selects
    exact ⟨edge.leftPayoff.positive_of_valid payoff.1, (probabilityAt_unit profile hp edge.right).1⟩
  · split at selects
    · obtain rfl := Option.some.inj selects
      exact ⟨edge.rightPayoff.positive_of_valid payoff.2, (probabilityAt_unit profile hp edge.left).1⟩
    · contradiction

theorem checkProfile_sound (ε : TFNP.Rational) (g : TwoActionGame) (profile : List TFNP.Rational)
    (h : checkProfile ε g profile = true) :
    profile.length = g.players.length ∧
    (∀ i, InUnit (probabilityAt profile i).toRat) ∧
    ∀ i < g.players.length, WellSupported ε.toRat (probabilityAt profile i).toRat
      (g.gain (fun j => (probabilityAt profile j).toRat) i) := by
  simp only [checkProfile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨he, width⟩, probs⟩, payoffs⟩, hs⟩ := h
  refine ⟨width, (fun i => (probabilityAt_unit profile probs i).2), ?_⟩
  intro i hi
  have test := hs i hi
  have pos := ((TFNP.Rational.valid_iff ε).mp he).1
  have ⟨den, unit⟩ := probabilityAt_unit profile probs i
  have degree := checkDegreeThree_degree _ _ _ test
  have supported := (checkDegreeThree_correct _ degree pos den unit
    (validInteractions g profile i probs payoffs)).mp test
  rw [g.gain_interactions] at supported
  exact supported

theorem checkProfile_complete (ε : TFNP.Rational) (g : TwoActionGame) (profile : List TFNP.Rational)
    (tolerance : ε.valid = true) (width : profile.length = g.players.length)
    (probabilities : ∀ q ∈ profile, Rational.probability q = true)
    (payoffs : ∀ edge ∈ g.edges, edge.validPayoffs = true)
    (degree : ∀ i < g.players.length, (g.interactions profile i).length ≤ 3)
    (supported : ∀ i < g.players.length, WellSupported ε.toRat (probabilityAt profile i).toRat
      (g.gain (fun j => (probabilityAt profile j).toRat) i)) :
    checkProfile ε g profile = true := by
  simp only [checkProfile, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨tolerance, width⟩, probabilities⟩, payoffs⟩, fun i hi => ?_⟩
  have pos := ((TFNP.Rational.valid_iff ε).mp tolerance).1
  have ⟨den, unit⟩ := probabilityAt_unit profile probabilities i
  apply (checkDegreeThree_correct _ (degree i hi) pos den unit
    (validInteractions g profile i probabilities payoffs)).mpr
  rw [g.gain_interactions]
  exact supported i hi

def ProfileInput := TFNP.Rational × TwoActionGame × List TFNP.Rational

def checkProfileInput (x : ProfileInput) : Bool := checkProfile x.1 x.2.1 x.2.2

ptime_compile checkProfileInput

end TFNP.Polymatrix
