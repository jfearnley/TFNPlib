import TFNP.Data.Polymatrix.TwoAction.Payoffs

/-!
# Exact support checks at degree at most three

A player contributes one payoff matrix per neighbor, paired with that
neighbor's probability of action one. The support test uses only exact
arithmetic and sums up to three gains before comparing with the tolerance.
-/

namespace TFNP.Polymatrix

def degreeThreeGain : List Interaction → Option Rational
  | [] => some Rational.zero
  | [(m, p)] => some (m.gainRaw p)
  | [(m, p), (n, q)] => some ((m.gainRaw p).addRaw (n.gainRaw q))
  | [(m, p), (n, q), (o, r)] => some (((m.gainRaw p).addRaw (n.gainRaw q)).addRaw (o.gainRaw r))
  | _ => none

def checkDegreeThree (ε p : Rational) (pairs : List Interaction) : Bool :=
  match degreeThreeGain pairs with
  | some gain => checkGain ε p gain
  | none => false

theorem degreeThreeGain_correct (pairs : List Interaction) (degree : pairs.length ≤ 3)
    (valid : ∀ m ∈ pairs, m.1.positive ∧ 0 < m.2.denominator) :
    ∃ r, degreeThreeGain pairs = some r ∧ 0 < r.denominator ∧
      r.toRat = (pairs.map (fun (m, p) => m.gain p.toRat)).sum := by
  have components (item : Interaction) (h : item ∈ pairs) :
      0 < (item.1.gainRaw item.2).denominator ∧
      (item.1.gainRaw item.2).toRat = item.1.gain item.2.toRat := by
    have ⟨matrix, prob⟩ := valid item h
    exact ⟨Matrix₂.gainRaw_pos matrix prob, Matrix₂.gainRaw_toRat matrix prob⟩
  rcases pairs with _ | ⟨⟨m, p⟩, rest⟩
  · exact ⟨Rational.zero, rfl, by decide, rfl⟩
  · obtain ⟨h0, eq0⟩ := components (m, p) (by simp)
    rcases rest with _ | ⟨⟨n, q⟩, rest⟩
    · exact ⟨m.gainRaw p, rfl, h0, by simpa using eq0⟩
    · obtain ⟨h1, eq1⟩ := components (n, q) (by simp)
      have h01 := Rational.addRaw_pos h0 h1
      have mix := Rational.addRaw_toRat h0 h1
      rcases rest with _ | ⟨⟨o, r⟩, rest⟩
      · refine ⟨(m.gainRaw p).addRaw (n.gainRaw q), rfl, h01, ?_⟩
        simp [mix, eq0, eq1]
      · obtain ⟨h2, eq2⟩ := components (o, r) (by simp)
        rcases rest with _ | ⟨⟨extra, prob⟩, rest⟩
        · refine ⟨((m.gainRaw p).addRaw (n.gainRaw q)).addRaw (o.gainRaw r),
            rfl, Rational.addRaw_pos h01 h2, ?_⟩
          simp [Rational.addRaw_toRat h01 h2, mix, eq0, eq1, eq2, add_assoc]
        · simp only [List.length_cons] at degree
          omega

theorem checkDegreeThree_correct {ε p : Rational} (pairs : List Interaction)
    (degree : pairs.length ≤ 3) (he : 0 < ε.denominator) (hp : 0 < p.denominator)
    (bounded : InUnit p.toRat) (valid : ∀ m ∈ pairs, m.1.positive ∧ 0 < m.2.denominator) :
    checkDegreeThree ε p pairs = true ↔
      WellSupported ε.toRat p.toRat (pairs.map (fun (m, p) => m.gain p.toRat)).sum := by
  obtain ⟨r, result, pos, rs⟩ := degreeThreeGain_correct pairs degree valid
  simp only [checkDegreeThree, result, checkGain_correct he hp pos bounded, rs]

theorem checkDegreeThree_degree (ε p : Rational) (pairs : List Interaction)
    (h : checkDegreeThree ε p pairs = true) : pairs.length ≤ 3 := by
  rcases pairs with _ | ⟨_, rest⟩
  · change 0 ≤ 3
    decide
  rcases rest with _ | ⟨_, rest⟩
  · change 1 ≤ 3
    decide
  rcases rest with _ | ⟨_, rest⟩
  · change 2 ≤ 3
    decide
  rcases rest with _ | ⟨_, _⟩
  · change 3 ≤ 3
    decide
  · change false = true at h
    contradiction

def ProfileNeighbors := Rational × Rational × List Interaction

def checkSupport (input : ProfileNeighbors) : Bool :=
  checkDegreeThree input.1 input.2.1 input.2.2

ptime_compile checkSupport

end TFNP.Polymatrix
