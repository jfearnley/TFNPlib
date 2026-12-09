module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridPorts

/-!
# Successor and predecessor on the ordered grid

Follow the selected direction's port, or keep the cell fixed when
there is no such port. Each real move has the opposite move as its
inverse. An inverse-equation violation away from the source is a
fully colored top-dimensional cell.
-/

namespace TFNP.Kuhn

@[expose] public section

def directionMatches (outgoing : Bool) (score : Int) : Bool :=
  if outgoing then score < 0 else 0 < score

theorem directionMatches_nonzero {outgoing : Bool} {score : Int}
    (signOK : directionMatches outgoing score = true) : score ≠ 0 := by
  cases outgoing <;> simp only [directionMatches, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at signOK <;> omega

theorem directionMatches_opposite (outgoing : Bool) (score : Int) :
    directionMatches (!outgoing) (-score) = directionMatches outgoing score := by
  cases outgoing <;> simp [directionMatches]

def ports (n : Nat) : List (Port n) := .up :: (List.finRange (n+1)).map .facet

@[simp] theorem mem_ports {n : Nat} (p : Port n) : p ∈ ports n := by
  cases p <;> simp [ports]

def GridCell.directedPort {height : Nat} {side : Int} (family : ColorFamily height side)
    (cell : GridCell height side) (outgoing : Bool) : Option (Port cell.dimension) :=
  (ports cell.dimension).find? (fun p => directionMatches outgoing ((cell.ref p).score family))

theorem GridCell.directedPort_eq_some {height : Nat} {side : Int} (family : ColorFamily height side)
    (cell : GridCell height side) (outgoing : Bool) (p : Port cell.dimension) :
    cell.directedPort family outgoing = some p ↔ directionMatches outgoing ((cell.ref p).score family) = true := by
  let test := fun p => directionMatches outgoing ((cell.ref p).score family)
  have found (q : Port cell.dimension) (h : cell.directedPort family outgoing = some q) : test q = true :=
    (List.find?_eq_some_iff_append.mp h).1
  refine ⟨found p, ?_⟩
  intro signOK
  cases selected : cell.directedPort family outgoing with
  | none =>
    have absent := List.find?_eq_none.mp selected p (mem_ports p)
    exact False.elim (absent signOK)
  | some q =>
    have alsoMatches := found q selected
    have sameDirection :
        ((cell.ref q).score family < 0 ∧ (cell.ref p).score family < 0) ∨
        (0 < (cell.ref q).score family ∧ 0 < (cell.ref p).score family) := by
      cases outgoing
      · exact .inr ⟨by simpa only [test, directionMatches, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true_eq] using alsoMatches, by simpa [directionMatches] using signOK⟩
      · exact .inl ⟨by simpa only [test, directionMatches, ↓reduceIte, decide_eq_true_eq] using alsoMatches,
          by simpa [directionMatches] using signOK⟩
    exact congrArg some (cell.simplex.portScore_unique_direction cell.bound _ q p sameDirection)

def GridCell.step {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool) : GridCell height side :=
  match chosen : cell.directedPort family outgoing with
  | none => cell
  | some p =>
    let active := directionMatches_nonzero ((cell.directedPort_eq_some family outgoing p).mp chosen)
    ((cell.ref p).partnerRef family sidePositive active).cell

@[simp] theorem GridCell.step_none {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool)
    (absent : cell.directedPort family outgoing = none) :
    cell.step family sidePositive outgoing = cell := by
  unfold step
  split
  · rfl
  · rename_i q eq
    rw [absent] at eq
    contradiction

theorem GridCell.step_some {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool) (p : Port cell.dimension)
    (chosen : cell.directedPort family outgoing = some p) (active : (cell.ref p).score family ≠ 0) :
    cell.step family sidePositive outgoing = ((cell.ref p).partnerRef family sidePositive active).cell := by
  unfold step
  split
  · rename_i eq
    rw [chosen] at eq
    contradiction
  · rename_i q eq
    have same := Option.some.inj (chosen.symm.trans eq)
    subst q
    rfl

theorem GridCell.step_back_of_port {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool) (p : Port cell.dimension)
    (chosen : cell.directedPort family outgoing = some p) :
    (cell.step family sidePositive outgoing).step family sidePositive (!outgoing) = cell := by
  have signOK := (cell.directedPort_eq_some family outgoing p).mp chosen
  let selected : ActivePort family := ⟨cell.ref p, directionMatches_nonzero signOK⟩
  let partner := selected.partner sidePositive
  have backSign : directionMatches (!outgoing) (partner.val.score family) = true := by
    rw [ActivePort.partner_score sidePositive selected, directionMatches_opposite]
    exact signOK
  have backChoice := (partner.val.cell.directedPort_eq_some family (!outgoing) partner.val.port).mpr backSign
  rw [cell.step_some family sidePositive outgoing p chosen selected.property]
  change partner.val.cell.step family sidePositive (!outgoing) = cell
  rw [partner.val.cell.step_some family sidePositive (!outgoing) partner.val.port backChoice partner.property]
  change (partner.partner sidePositive).val.cell = cell
  rw [ActivePort.partner_involutive sidePositive selected]
  rfl

def GridCell.start (height : Nat) (side : Int) : GridCell height side :=
  ⟨0, Nat.zero_le height, ⟨Fin.elim0, Equiv.refl _⟩,
    ⟨fun i => i.elim0, fun i => i.elim0, fun {i} => i.elim0, fun {i} => i.elim0⟩⟩

theorem GridCell.eq_start_of_zero {height : Nat} {side : Int} (cell : GridCell height side)
    (zero : cell.dimension = 0) : cell = GridCell.start height side := by
  rcases cell with ⟨n,bound,⟨origin,order⟩,domain⟩
  change n = 0 at zero
  subst n
  have originEq : origin = Fin.elim0 := funext (fun i => i.elim0)
  have orderEq : order = Equiv.refl _ := Equiv.ext (fun i => i.elim0)
  cases originEq
  cases orderEq
  rfl

theorem GridCell.start_score {height : Nat} {side : Int} (family : ColorFamily height side)
    (positive : 0 < height) :
    ((GridCell.start height side).ref .up).score family = -1 :=
  Simplex.portScore_base positive (GridCell.start height side).simplex (family.color 0 (Nat.zero_le height))

theorem GridCell.start_outgoing {height : Nat} {side : Int} (family : ColorFamily height side)
    (positive : 0 < height) :
    (GridCell.start height side).directedPort family true = some .up := by
  apply ((GridCell.start height side).directedPort_eq_some family true .up).mpr
  rw [GridCell.start_score family positive]
  rfl

theorem GridCell.start_incoming {height : Nat} {side : Int} (family : ColorFamily height side)
    (positive : 0 < height) :
    (GridCell.start height side).directedPort family false = none := by
  cases found : (GridCell.start height side).directedPort family false with
  | none => rfl
  | some p =>
    have impossible := ((GridCell.start height side).directedPort_eq_some family false p).mp found
    cases p with
    | up =>
      rw [GridCell.start_score family positive] at impossible
      exact False.elim (Bool.noConfusion impossible)
    | facet k => exact False.elim (Bool.noConfusion impossible)

theorem GridCell.start_step {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (positive : 0 < height) :
    (GridCell.start height side).step family sidePositive false = GridCell.start height side ∧
      (GridCell.start height side).step family sidePositive true ≠ GridCell.start height side := by
  let source := GridCell.start height side
  refine ⟨source.step_none family sidePositive false (GridCell.start_incoming family positive), ?_⟩
  have chosen := GridCell.start_outgoing family positive
  have active := directionMatches_nonzero ((source.directedPort_eq_some family true .up).mp chosen)
  rw [source.step_some family sidePositive true .up chosen active]
  intro equal
  have dimensions := congrArg GridCell.dimension equal
  change 1 = 0 at dimensions
  omega

theorem GridCell.break_is_full {height : Nat} {side : Int} (family : ColorFamily height side)
    (sidePositive : 0 < side) (cell : GridCell height side) (outgoing : Bool)
    (notStart : cell ≠ GridCell.start height side)
    (broken : (cell.step family sidePositive outgoing).step family sidePositive (!outgoing) ≠ cell) :
    cell.dimension = height ∧ (cell.simplex.labels (family.color cell.dimension cell.bound)).Panchromatic := by
  have absent : cell.directedPort family outgoing = none := by
    cases h : cell.directedPort family outgoing with
    | none => rfl
    | some p => exact False.elim (broken (cell.step_back_of_port family sidePositive outgoing p h))
  have selected : ∃ p, cell.directedPort family (!outgoing) = some p := by
    cases returning : cell.directedPort family (!outgoing) with
    | some p => exact ⟨p,rfl⟩
    | none =>
      have same := cell.step_none family sidePositive outgoing absent
      have back := cell.step_none family sidePositive (!outgoing) returning
      exact False.elim (broken (by rw [same, back]))
  obtain ⟨p, picked⟩ := selected
  have signOK := (cell.directedPort_eq_some family (!outgoing) p).mp picked
  have active := directionMatches_nonzero signOK
  rcases cell.simplex.portScore_pair_or_endpoint cell.bound (family.color cell.dimension cell.bound) p active with
    ⟨q, opposite, _⟩ | ⟨endCase, _⟩
  · have reverseMatches : directionMatches outgoing ((cell.ref q).score family) = true := by
      change directionMatches outgoing
        (cell.simplex.portScore height (family.color cell.dimension cell.bound) q) = true
      rw [opposite]
      let value := cell.simplex.portScore height (family.color cell.dimension cell.bound) p
      have expected : directionMatches (!outgoing) value = true := signOK
      simpa only [Bool.not_not] using (directionMatches_opposite (!outgoing) value).trans expected
    have conflicting := (cell.directedPort_eq_some family outgoing q).mpr reverseMatches
    rw [absent] at conflicting
    cases conflicting
  · exact endCase.resolve_left (fun zero => notStart (cell.eq_start_of_zero zero))

end

end TFNP.Kuhn
