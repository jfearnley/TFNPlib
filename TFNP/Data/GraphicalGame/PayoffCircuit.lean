import TFNP.Data.GraphicalGame.Basic
import TFNP.Data.Circuit.RationalTrace.Blocks

/-!
# Arithmetic circuits for local graphical-game payoffs

Emit the two branches of the payoff tensor in postorder. At each internal
node, a five-gate block interpolates the branch scores with the
corresponding neighbor's probability.
-/

namespace TFNP.GraphicalGame

open RationalCircuit

def PayoffTable.gateCount : PayoffTable → Nat
  | .leaf .. => 1
  | .branch zero one => zero.gateCount + one.gateCount + 5

def PayoffTable.outputWire (table : PayoffTable) (base : Nat) : Nat :=
  base + table.gateCount - 1

def interpolationGates (fresh probability lowWire highWire : Nat) : List Gate :=
  [.constant Rational.one, .sub fresh probability,
    .mul (fresh + 1) lowWire, .mul probability highWire, .add (fresh + 2) (fresh + 3)]

def PayoffTable.scoreGates (table : PayoffTable) (pins : List Nat) (base : Nat) (action : Bool) : List Gate :=
  match table with
  | .leaf zero one => [.constant (if action then one else zero)]
  | .branch zero one =>
    let mid := base + zero.gateCount
    let fresh := mid + one.gateCount
    zero.scoreGates (pins.drop 1) base action ++ one.scoreGates (pins.drop 1) mid action ++
      interpolationGates fresh (pins.headD 0) (zero.outputWire base) (one.outputWire mid)

theorem PayoffTable.gateCount_pos (table : PayoffTable) : 0 < table.gateCount := by
  cases table <;> simp [PayoffTable.gateCount]

theorem PayoffTable.outputWire_lt (table : PayoffTable) (base : Nat) :
    table.outputWire base < base + table.gateCount := by
  unfold PayoffTable.outputWire
  have positive := table.gateCount_pos
  omega

@[simp] theorem PayoffTable.scoreGates_length (table : PayoffTable) (pins : List Nat) (base : Nat) (action : Bool) :
    (table.scoreGates pins base action).length = table.gateCount := by
  induction table generalizing pins base with
  | leaf zero one => rfl
  | branch zero one ihZero ihOne =>
    simp [PayoffTable.scoreGates, PayoffTable.gateCount, interpolationGates, ihZero, ihOne, Nat.add_assoc]

private theorem interpolationGates_valid (ports fresh probability lowWire highWire : Nat)
    (hp : probability < fresh) (hz : lowWire < fresh) (ho : highWire < fresh) :
    validGates ports fresh (interpolationGates fresh probability lowWire highWire) = true := by
  have literal : Rational.one.valid = true := by
    simp [Rational.valid, Rational.gcd_eq, Rational.one]
  simp [interpolationGates, validGates, Gate.ready, literal]
  omega

theorem PayoffTable.scoreGates_valid (table : PayoffTable) (ports base : Nat) (pins : List Nat)
    (action : Bool) (ready : ∀ pin ∈ pins, pin < base) (valid : table.valid pins.length = true) :
    validGates ports base (table.scoreGates pins base action) = true := by
  induction table generalizing base pins with
  | leaf zero one =>
    cases pins with
    | nil =>
      simp only [List.length_nil, PayoffTable.valid, Bool.and_eq_true] at valid
      have hz := ((Polymatrix.Rational.probability_iff zero).mp valid.1).1
      have ho := ((Polymatrix.Rational.probability_iff one).mp valid.2).1
      cases action <;> simp [PayoffTable.scoreGates, validGates, Gate.ready, hz, ho]
    | cons pin pins => simp [PayoffTable.valid] at valid
  | branch zero one ihZero ihOne =>
    cases pins with
    | nil => simp [PayoffTable.valid] at valid
    | cons pin pins =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      have pinEarly := ready pin List.mem_cons_self
      have tailEarly p (h : p ∈ pins) := ready p (List.mem_cons_of_mem pin h)
      have first := ihZero base pins tailEarly valid.1
      have second := ihOne (base + zero.gateCount) pins
        (fun p present => (tailEarly p present).trans_le (Nat.le_add_right ..)) valid.2
      have last := interpolationGates_valid ports ((base + zero.gateCount) + one.gateCount)
        pin (zero.outputWire base) (one.outputWire (base + zero.gateCount))
        (pinEarly.trans_le (by omega)) ((zero.outputWire_lt base).trans_le (Nat.le_add_right ..))
        (one.outputWire_lt (base + zero.gateCount))
      simpa only [PayoffTable.scoreGates, List.drop_succ_cons, List.drop_zero, List.headD_cons,
        validGates_append, List.length_append, PayoffTable.scoreGates_length, Nat.add_assoc,
        Bool.and_eq_true] using And.intro (And.intro first second) last

private theorem interpolationGates_value {ports values : Nat → Rat} {fresh probability lowWire highWire : Nat}
    (evaluated : Evaluated ports values fresh (interpolationGates fresh probability lowWire highWire)) :
    values (fresh + 4) = (1 - values probability) * values lowWire + values probability * values highWire := by
  have hOne : values fresh = 1 := evaluated 0 (by change 0 < 5; decide)
  have hComplement : values (fresh + 1) = values fresh - values probability := evaluated 1 (by change 1 < 5; decide)
  have hZero : values (fresh + 2) = values (fresh + 1) * values lowWire := evaluated 2 (by change 2 < 5; decide)
  have hRight : values (fresh + 3) = values probability * values highWire := evaluated 3 (by change 3 < 5; decide)
  have hSum : values (fresh + 4) = values (fresh + 2) + values (fresh + 3) := evaluated 4 (by change 4 < 5; decide)
  rw [hSum, hZero, hRight, hComplement, hOne]

theorem PayoffTable.scoreGates_value (table : PayoffTable) (pins : List Nat) (base : Nat)
    (action : Bool) {ports values : Nat → Rat}
    (valid : table.valid pins.length = true)
    (evaluated : Evaluated ports values base (table.scoreGates pins base action)) :
    values (table.outputWire base) = table.value (pins.map values) action := by
  induction table generalizing pins base with
  | leaf zero one =>
    have h : values (base + 0) = (if action then one else zero).toRat := evaluated 0 (by change 0 < 1; decide)
    cases action <;> simpa [PayoffTable.outputWire, PayoffTable.gateCount, PayoffTable.value] using h
  | branch zero one ihZero ihOne =>
    cases pins with
    | nil => simp [PayoffTable.valid] at valid
    | cons pin pins =>
      simp only [List.length_cons, PayoffTable.valid, Bool.and_eq_true] at valid
      simp only [PayoffTable.scoreGates, List.drop_succ_cons, List.drop_zero, List.headD_cons] at evaluated
      obtain ⟨children, suffix⟩ := evaluated.append
      obtain ⟨left, right⟩ := children.append
      simp only [List.length_append, PayoffTable.scoreGates_length] at suffix
      simp only [PayoffTable.scoreGates_length] at right
      have suffixAt : Evaluated ports values (base + zero.gateCount + one.gateCount)
          (interpolationGates (base + zero.gateCount + one.gateCount) pin (zero.outputWire base)
            (one.outputWire (base + zero.gateCount))) := by
        simpa only [Nat.add_assoc] using suffix
      have finish := interpolationGates_value suffixAt
      rw [ihZero pins base valid.1 left, ihOne pins (base + zero.gateCount) valid.2 right] at finish
      simp only [PayoffTable.outputWire, PayoffTable.gateCount, List.map_cons, PayoffTable.value]
      rw [show base + (zero.gateCount + one.gateCount + 5) - 1 =
        base + (zero.gateCount + one.gateCount) + 4 by omega]
      simpa only [Nat.add_assoc] using finish

end TFNP.GraphicalGame
