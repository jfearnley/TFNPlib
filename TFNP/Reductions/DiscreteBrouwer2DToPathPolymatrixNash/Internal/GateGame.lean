import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram

/-!
# Compile eight-register instructions to the caterpillar game

There is a variable player at each program layer and a constraint player
between adjacent layers. Every spine player has one mixer leaf. Eight
pairs on a constraint player enforce the next layer and its last two
pairs send the output towards the input. In the two end layers the
return wires are connected to the corresponding input and output
registers.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram

private def one : Rational := ⟨1, 1⟩

def indicator (test : Bool) : Rational :=
  if test then one else Rational.zero

def register (action : Nat) : Nat := action / 2

def signal (action : Nat) : Bool := action % 2 == 1

def atom (action : Nat) (index : Nat) : Rational :=
  indicator (signal action && register action == index)

def gateCoefficient (gate : Gate) (action : Nat) : Rational :=
  let sel := atom action
  match gate with
  | .constant v => v.mulRaw ⟨1, 10⟩
  | .copy i => sel i
  | .add i j => (sel i).addRaw (sel j)
  | .sub i j => (sel i).subRaw (sel j)
  | .scale factor i => factor.mulRaw (sel i)

def gateBound : Gate → Nat
  | .constant v | .scale v _ => v.numerator.natAbs + 1
  | .copy _ | .add _ _ | .sub _ _ => 2

def payoffsBound (p : Program) : Nat :=
  2 + (p.map fun step => gateBound step.gate).sum

def mixerStake (p : Program) : Rational :=
  ⟨Int.ofNat (40 * payoffsBound p + 1), 1⟩

def mixerInteraction (stake : Rational) : Interaction :=
  ⟨matrix 20 20 (fun a b => if register a == register b then stake else Rational.zero),
    matrix 20 20 (fun a b => if register a == register b then stake.negate else Rational.zero)⟩

def idleInteraction : Interaction := ⟨[], []⟩

/-- A constraint slot feeds forward for slots 0 through 7 and feeds back
for slots 8 and 9. Its source and target are on opposite sides. -/
structure GateRule where
  forward : Bool
  target : Nat
  operation : Gate

def gateRule (step : Step) (first last : Bool) (slot : Nat) : GateRule :=
  if slot < 8 then ⟨true, slot, step.gateAt slot⟩
  else
    let read := if last then slot - 8 else slot
    let write := if first then slot - 8 else slot
    ⟨false, write, .copy read⟩

def variablePayoff (rule : GateRule) (onRight : Bool) (a c : Nat) : Rational :=
  indicator (rule.forward == onRight && register a == rule.target && signal a != signal c)

def constraintPayoff (rule : GateRule) (onRight : Bool) (c a : Nat) : Rational :=
  if rule.forward == onRight then
    indicator (signal c && signal a && register a == rule.target)
  else if signal c then Rational.zero
  else gateCoefficient rule.operation a

def variableToConstraint (step : Step) (first last : Bool) : Interaction :=
  ⟨matrix 20 20 (fun a c => variablePayoff (gateRule step first last (register c)) false a c),
    matrix 20 20 (fun c a => constraintPayoff (gateRule step first last (register c)) false c a)⟩

def constraintToVariable (step : Step) (first last : Bool) : Interaction :=
  ⟨matrix 20 20 (fun c a => constraintPayoff (gateRule step first last (register c)) true c a),
    matrix 20 20 (fun a c => variablePayoff (gateRule step first last (register c)) true a c)⟩

def stepLinks (input : Interaction × Step × Bool × Bool) : List Link :=
  let (mixer, step, first, last) := input
  [⟨variableToConstraint step first last, mixer⟩, ⟨constraintToVariable step first last, mixer⟩]

def linksFrom (mixer : Interaction) (first : Bool) : Program → Data
  | [] => []
  | step :: rest => stepLinks (mixer, step, first, rest.isEmpty) ++ linksFrom mixer false rest

def links (p : Program) : Data :=
  let mixer := mixerInteraction (mixerStake p)
  ⟨idleInteraction, mixer⟩ :: linksFrom mixer true p

theorem linksFrom_length (mixer : Interaction) (first : Bool) (p : Program) :
    (linksFrom mixer first p).length = 2 * p.length := by
  induction p generalizing first with
  | nil => rfl
  | cons step tail ih =>
    simp only [linksFrom, List.length_append, stepLinks, List.length_cons, List.length_nil, ih]
    omega

@[simp] theorem links_length (p : Program) : (links p).length = 2 * p.length + 1 := by
  simp only [links, List.length_cons, linksFrom_length]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
