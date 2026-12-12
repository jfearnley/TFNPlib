import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.TermAssembly

/-!
# Quadratic objective for a sequence of truncated affine gates

The first two variables are the circuit inputs. Allocate one output
variable and two slack variables per gate. Successive gates are weighted
by successive powers of the same positive decay factor. The last
linear term minimizes the last output at the next weight.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open PTime.Encoding

def AffineGate.ValidAt (g : AffineGate) (i : Nat) : Prop :=
  g.left < i ∧ g.right < i ∧
    0 < g.leftWeight.denominator ∧ 0 < g.rightWeight.denominator ∧ 0 < g.bias.denominator

def CircuitReady : Nat → List AffineGate → Prop
  | _, [] => True
  | i, g :: gs => g.ValidAt i ∧ CircuitReady (i+1) gs

def gateVariables (endWire nextWire : Nat) : GateVariables :=
  let upper := endWire + 2*(nextWire-2)
  ⟨nextWire, upper, upper+1⟩

def scheduledTerms (endWire : Nat) (k decay : Rational) :
    Nat → Rational → List AffineGate → List QuadraticTerms
  | i, weight, [] => [⟨[(i-1,weight)],[]⟩]
  | i, weight, g :: gs =>
    (gateTerms g (gateVariables endWire i) k).scale weight ::
      scheduledTerms endWire k decay (i+1) (weight.mulRaw decay) gs

def buildQuadratic (gates : List AffineGate) (k decay : Rational) : Instance :=
  let endWire := gates.length+2
  (QuadraticTerms.combine (scheduledTerms endWire k decay 2 Rational.one gates)).materialize
    (endWire + 2*gates.length)

private theorem variables_bounds (endWire i : Nat) (first : 2 ≤ i) (inside : i < endWire) :
    let v := gateVariables endWire i
    v.output < endWire+2*(endWire-2) ∧
      v.upper < endWire+2*(endWire-2) ∧ v.lower < endWire+2*(endWire-2) := by
  change i < endWire+2*(endWire-2) ∧ endWire+2*(i-2) < endWire+2*(endWire-2) ∧
    endWire+2*(i-2)+1 < endWire+2*(endWire-2)
  omega

private theorem gateTerms_bounded (g : AffineGate) (v : GateVariables) (k : Rational) (n : Nat)
    (left : g.left < n) (right : g.right < n) (output : v.output < n)
    (upper : v.upper < n) (lower : v.lower < n) :
    (∀ t ∈ (gateTerms g v k).linear, t.1 < n) ∧
      (∀ t ∈ (gateTerms g v k).quadratic, t.left < n ∧ t.right < n) := by
  simp [gateTerms, left, right, output, upper, lower]

private theorem gateTerms_linear_pos (g : AffineGate) (v : GateVariables) (k : Rational) (i : Nat)
    (valid : g.ValidAt i) (positive : 0 < k.denominator) :
    ∀ t ∈ (gateTerms g v k).linear, 0 < t.2.denominator := by
  obtain ⟨_,_,a,b,c⟩ := valid
  have twoPos : 0 < (⟨2,1⟩ : Rational).denominator := by decide
  have onePos : 0 < Rational.one.denominator := by decide
  have p := Rational.mulRaw_pos twoPos c
  have d := Rational.mulRaw_pos twoPos positive
  have signed := (Rational.negate_pos _).mpr p
  have minus := Rational.subRaw_pos onePos c
  intro t ht
  simp only [gateTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact signed
  · exact Rational.mulRaw_pos p a
  · exact Rational.mulRaw_pos p b
  · exact Rational.mulRaw_pos d minus
  · exact Rational.mulRaw_pos d c

private theorem scheduledTerms_bounds (endWire : Nat) (k decay : Rational) (i : Nat) (weight : Rational)
    (gates : List AffineGate) (first : 2 ≤ i) (endAt : i + gates.length = endWire)
    (valid : CircuitReady i gates) (kPos : 0 < k.denominator)
    (decayPos : 0 < decay.denominator) (weightPos : 0 < weight.denominator) :
    let n := endWire+2*(endWire-2)
    let q := QuadraticTerms.combine (scheduledTerms endWire k decay i weight gates)
    (∀ t ∈ q.linear, t.1 < n ∧ 0 < t.2.denominator) ∧
      (∀ t ∈ q.quadratic, t.left < n ∧ t.right < n) := by
  induction gates generalizing i weight with
  | nil =>
    change i + 0 = endWire at endAt
    have output : i-1 < endWire+2*(endWire-2) := by omega
    simp [scheduledTerms, QuadraticTerms.combine, output, weightPos]
  | cons g gs ih =>
    obtain ⟨ready,rest⟩ := valid
    have inside : i < endWire := by simp only [List.length_cons] at endAt; omega
    let v := gateVariables endWire i
    let n := endWire+2*(endWire-2)
    have bounds : v.output < n ∧ v.upper < n ∧ v.lower < n := variables_bounds endWire i first inside
    have headBounds := gateTerms_bounded g v k n
      (ready.1.trans_le (by dsimp only [n]; omega))
      (ready.2.1.trans_le (by dsimp only [n]; omega)) bounds.1 bounds.2.1 bounds.2.2
    have headPos := gateTerms_linear_pos g v k i ready kPos
    have tail := ih (i+1) (weight.mulRaw decay) (by omega)
      (by simp only [List.length_cons] at endAt; omega) rest (Rational.mulRaw_pos weightPos decayPos)
    simp only [scheduledTerms, QuadraticTerms.combine, List.flatMap_cons] at tail ⊢
    constructor
    · intro t member
      rcases List.mem_append.mp member with head | other
      · obtain ⟨term, present, rfl⟩ := List.mem_map.mp head
        exact ⟨headBounds.1 term present, Rational.mulRaw_pos weightPos (headPos term present)⟩
      · exact tail.1 t other
    · intro t member
      rcases List.mem_append.mp member with head | other
      · obtain ⟨term, present, rfl⟩ := List.mem_map.mp head
        exact headBounds.2 term present
      · exact tail.2 t other

theorem buildQuadratic_width (gates : List AffineGate) (k decay : Rational) :
    (buildQuadratic gates k decay).linear.length = gates.length+2+2*gates.length := by
  simp [buildQuadratic, QuadraticTerms.materialize_width]

theorem buildQuadratic_valid (gates : List AffineGate) (k decay : Rational)
    (valid : CircuitReady 2 gates) (kPos : 0 < k.denominator) (decayPos : 0 < decay.denominator) :
    (buildQuadratic gates k decay).valid = true := by
  have bounds := scheduledTerms_bounds (gates.length+2) k decay 2 Rational.one gates
    (by decide) (by omega) valid kPos decayPos (by decide)
  exact QuadraticTerms.materialize_valid _ _ bounds.2

/-- Value of the original scaled penalties, expressed in the same gate
order as the generated quadratic. -/
def penaltyValue (endWire : Nat) (k decay : Rat) (x : Nat → Rat) :
    Nat → Rat → List AffineGate → Rat
  | i, weight, [] => weight*x (i-1)
  | i, weight, g :: gs =>
    let v := gateVariables endWire i
    weight*gatePenalty k (g.value x 0) (x v.output) (x v.upper) (x v.lower) +
      penaltyValue endWire k decay x (i+1) (weight*decay) gs

def discardedConstant (decay : Rat) : Rat → List AffineGate → Rat
  | _, [] => 0
  | weight, g :: gs => weight*g.bias.toRat^2 + discardedConstant decay (weight*decay) gs

private theorem scheduledTerms_value (endWire : Nat) (k decay weight : Rational)
    (x : Nat → Rat) (i : Nat) (gates : List AffineGate) (valid : CircuitReady i gates) :
    (QuadraticTerms.combine (scheduledTerms endWire k decay i weight gates)).value x +
      discardedConstant decay.toRat weight.toRat gates =
      penaltyValue endWire k.toRat decay.toRat x i weight.toRat gates := by
  induction gates generalizing i weight with
  | nil => simp [scheduledTerms, QuadraticTerms.combine, QuadraticTerms.value, discardedConstant, penaltyValue]
  | cons g gs ih =>
    have ready := valid.1
    have head := gateTerms_value g (gateVariables endWire i) k x ready.2.2.2.2
    have tail := ih (weight.mulRaw decay) (i+1) valid.2
    rw [QuadraticTerms.combine_value] at tail ⊢
    simp only [scheduledTerms, List.map_cons, List.sum_cons, discardedConstant, penaltyValue,
      QuadraticTerms.scale_value, Rational.mulRaw_toRat] at tail ⊢
    nlinarith only [congrArg (weight.toRat*·) head, tail]

theorem buildQuadratic_objective (gates : List AffineGate) (k decay : Rational) (x : Nat → Rat)
    (valid : CircuitReady 2 gates) (kPos : 0 < k.denominator) (decayPos : 0 < decay.denominator) :
    (buildQuadratic gates k decay).objective x + discardedConstant decay.toRat 1 gates =
      penaltyValue (gates.length+2) k.toRat decay.toRat x 2 1 gates := by
  have bounds := scheduledTerms_bounds (gates.length+2) k decay 2 Rational.one gates
    (by decide) (by omega) valid kPos decayPos (by decide)
  unfold buildQuadratic
  dsimp only
  rw [QuadraticTerms.materialize_value (gates.length+2+2*gates.length) _ _
    (fun t h => (bounds.1 t h).1)
    (fun t h => (bounds.1 t h).2)]
  simpa only [Rational.toRat_one] using scheduledTerms_value (gates.length+2) k decay Rational.one x 2 gates valid

end TFNP.QuadraticKKT.Backpropagation
