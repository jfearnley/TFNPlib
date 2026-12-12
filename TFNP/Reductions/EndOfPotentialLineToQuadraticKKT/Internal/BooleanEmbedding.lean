import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BranchRealization
import TFNP.Data.Circuit.NandNetlist
import TFNP.Data.Circuit.BooleanArithmetic

/-!
# Robust simulation of a Boolean netlist

The existing NAND translation gives wire indices for the Boolean
part of the sampling circuit. Interpret its NOT and NAND gates as
clipping gates with slack on both sides of the clipping interval.
Thus arbitrary small gate perturbations leave exact bit inputs and
outputs unchanged.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanCircuit BooleanArithmetic

def nandWireAddress (inputs : List Nat) (base : Nat) : Wire → Nat
  | .input i => inputs[i]?.getD 0
  | .gate i => base+i

def embedNandGate (inputs : List Nat) (base : Nat) : NandGate → AffineGate
  | .invert a =>
    ⟨nandWireAddress inputs base a,0,⟨-3,1⟩,⟨0,1⟩,⟨2,1⟩⟩
  | .nand a b =>
    ⟨nandWireAddress inputs base a,nandWireAddress inputs base b,⟨-3,1⟩,⟨-3,1⟩,⟨5,1⟩⟩

private theorem clip_of_nonpos (x : Rat) (h : x ≤ 0) : clip x = 0 :=
  max_eq_left ((min_le_right 1 x).trans h)

private theorem clip_of_one_le (x : Rat) (h : 1 ≤ x) : clip x = 1 := by
  simp [clip,min_eq_left h]

private theorem invert_bit (a : Bool) (offset : Rat) (bounded : |offset| ≤ 1/2) :
    clip (-(3 : Rat)*bit a+2+offset) = bit (!a) := by
  cases a <;> simp only [bit,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  · exact clip_of_one_le _ (by linarith only [(abs_le.mp bounded).1])
  · exact clip_of_nonpos _ (by linarith only [(abs_le.mp bounded).2])

private theorem nand_bit (a b : Bool) (offset : Rat) (bounded : |offset| ≤ 1/2) :
    clip (-(3 : Rat)*bit a-(3 : Rat)*bit b+5+offset) = bit (!(a && b)) := by
  cases a <;> cases b <;>
    simp only [bit,Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_eq_true,↓reduceIte]
  all_goals first
    | exact clip_of_one_le _ (by linarith only [(abs_le.mp bounded).1])
    | exact clip_of_nonpos _ (by linarith only [(abs_le.mp bounded).2])

private theorem embedNandGate_value (inputs : List Nat) (base : Nat) (gate : NandGate)
    (offset : Rat) (bounded : |offset| ≤ 1/2) (y : Nat → Rat) (bits prior : Bits)
    (scope : gate.inScope inputs.length prior.length)
    (reads : ∀ w, w.inScope inputs.length prior.length →
      y (nandWireAddress inputs base w) = bit (w.read bits prior)) :
    clip ((embedNandGate inputs base gate).value y offset) = bit (gate.eval bits prior) := by
  cases gate with
  | invert a =>
    have value := reads a scope
    change clip ((⟨-3,1⟩ : Rational).toRat*y (nandWireAddress inputs base a) +
      (⟨0,1⟩ : Rational).toRat*y 0+(⟨2,1⟩ : Rational).toRat+offset) = bit (!(a.read bits prior))
    rw [value, show (⟨-3,1⟩ : Rational).toRat = -(3 : Rat) by norm_num [Rational.toRat_eq_div],
      show (⟨0,1⟩ : Rational).toRat = 0 by norm_num [Rational.toRat_eq_div], zero_mul, add_zero,
      show (⟨2,1⟩ : Rational).toRat = (2 : Rat) by norm_num [Rational.toRat_eq_div]]
    exact invert_bit _ _ bounded
  | nand a b =>
    have left := reads a scope.1
    have right := reads b scope.2
    change clip ((⟨-3,1⟩ : Rational).toRat*y (nandWireAddress inputs base a) +
      (⟨-3,1⟩ : Rational).toRat*y (nandWireAddress inputs base b)+(⟨5,1⟩ : Rational).toRat+offset) =
        bit (!(a.read bits prior && b.read bits prior))
    rw [left,right, show (⟨-3,1⟩ : Rational).toRat = -(3 : Rat) by norm_num [Rational.toRat_eq_div],
      show (⟨5,1⟩ : Rational).toRat = (5 : Rat) by norm_num [Rational.toRat_eq_div]]
    have same : -(3 : Rat)*bit (a.read bits prior) + -(3 : Rat)*bit (b.read bits prior) =
        -(3 : Rat)*bit (a.read bits prior) - (3 : Rat)*bit (b.read bits prior) := by ring
    rw [same]
    exact nand_bit _ _ _ bounded

def NandReady (inputWidth : Nat) : Nat → List NandGate → Prop
  | _, [] => True
  | i, g :: gs => g.inScope inputWidth i ∧ NandReady inputWidth (i+1) gs

theorem nandReady_of_topological (width : Nat) (gates : List NandGate)
    (ready : NandGate.topological width gates) : NandReady width 0 gates := by
  suffices generalized : ∀ i, (∀ g j, (g,j) ∈ gates.zipIdx i → g.inScope width j) →
      NandReady width i gates by exact generalized 0 ready
  clear ready
  induction gates with
  | nil => exact fun _ _ => trivial
  | cons g gs ih =>
    intro i ready
    exact ⟨ready g i (by simp), ih (i+1) (fun next index member =>
      ready next index (by simp [List.zipIdx_cons,member]))⟩

theorem embedNandGates_ready (inputs : List Nat) (base : Nat) (basePos : 0 < base)
    (wireBound : ∀ next ∈ inputs, next < base) (gates : List NandGate) (i : Nat)
    (ready : NandReady inputs.length i gates) :
    CircuitReady (base+i) (gates.map (embedNandGate inputs base)) := by
  induction gates generalizing i with
  | nil => trivial
  | cons g gs ih =>
    have address (w : Wire) (scope : w.inScope inputs.length i) : nandWireAddress inputs base w < base+i := by
      cases w with
      | input j =>
        have fits : j < inputs.length := scope
        have le := wireBound inputs[j] (List.getElem_mem fits)
        simpa only [nandWireAddress,List.getElem?_eq_getElem fits,Option.getD_some] using
          le.trans_le (Nat.le_add_right base i)
      | gate j => exact Nat.add_lt_add_left scope base
    obtain ⟨head,tail⟩ := ready
    change (embedNandGate inputs base g).ValidAt (base+i) ∧
      CircuitReady (base+i+1) (gs.map (embedNandGate inputs base))
    refine ⟨?_,ih (i+1) tail⟩
    have denominator : 0 < (1 : Nat) := Nat.zero_lt_one
    cases g with
    | invert a => exact ⟨address a head,basePos.trans_le (Nat.le_add_right base i),
        denominator,denominator,denominator⟩
    | nand a b => exact ⟨address a head.1,address b head.2,denominator,denominator,denominator⟩

private def ReadsNand (inputs : List Nat) (base : Nat) (bits prior : Bits) (y : Nat → Rat) : Prop :=
  ∀ w, w.inScope inputs.length prior.length →
    y (nandWireAddress inputs base w) = bit (w.read bits prior)

private theorem readsNand_step (inputs : List Nat) (base : Nat) (bits prior : Bits)
    (y : Nat → Rat) (wireBound : ∀ next ∈ inputs, next < base)
    (reads : ReadsNand inputs base bits prior y) (g : NandGate)
    (scope : g.inScope inputs.length prior.length)
    (offset : Rat) (bounded : |offset| ≤ 1/2) :
    ReadsNand inputs base bits (prior++[g.eval bits prior])
      (enterValue (embedNandGate inputs base g) offset (base+prior.length) y) := by
  intro w available
  cases w with
  | input j =>
    have fits : j < inputs.length := available
    have h : nandWireAddress inputs base (.input j) < base :=
      by simpa [nandWireAddress,List.getElem?_eq_getElem fits] using wireBound inputs[j] (List.getElem_mem fits)
    rw [enterValue,Function.update_of_ne (by omega)]
    exact reads (.input j) fits
  | gate j =>
    have fits : j < prior.length+1 := by simpa [Wire.inScope] using available
    by_cases old : j < prior.length
    · have h : nandWireAddress inputs base (.gate j) ≠ base+prior.length := by
        change base+j ≠ base+prior.length
        omega
      rw [enterValue,Function.update_of_ne h]
      simpa only [Wire.read,List.getElem?_append_left old] using reads (.gate j) old
    · have here : j = prior.length := by omega
      subst j
      change (Function.update y (base+prior.length) (clip ((embedNandGate inputs base g).value y offset)))
        (base+prior.length) = bit ((prior++[g.eval bits prior])[prior.length]?.getD false)
      rw [Function.update_self,List.getElem?_append_right (le_refl _),Nat.sub_self,
        List.getElem?_cons_zero,Option.getD_some]
      exact embedNandGate_value inputs base g offset bounded y bits prior scope reads

private theorem runNand_reads (inputs : List Nat) (base : Nat) (bits prior : Bits)
    (y : Nat → Rat) (gates : List NandGate) (perturbed : List (AffineGate × Rat))
    (wireBound : ∀ next ∈ inputs, next < base)
    (ready : NandReady inputs.length prior.length gates)
    (agrees : perturbed.map Prod.fst = gates.map (embedNandGate inputs base))
    (bounded : ∀ stage ∈ perturbed, |stage.2| ≤ 1/2)
    (reads : ReadsNand inputs base bits prior y) :
    ReadsNand inputs base bits (NandGate.evalGates bits prior gates)
      (runClipped perturbed (base+prior.length) y) := by
  induction gates generalizing prior y perturbed with
  | nil =>
    have empty : perturbed = [] := List.map_eq_nil_iff.mp agrees
    subst perturbed
    exact reads
  | cons g gs ih =>
    cases perturbed with
    | nil => simp at agrees
    | cons s ss =>
      obtain ⟨head,tail⟩ := List.cons.inj agrees
      have priorReady : NandReady inputs.length (prior++[g.eval bits prior]).length gs := by
        simpa using ready.2
      have newReads := readsNand_step inputs base bits prior y wireBound reads g ready.1 s.2
        (bounded s List.mem_cons_self)
      have final := ih (prior++[g.eval bits prior])
        (enterValue (embedNandGate inputs base g) s.2 (base+prior.length) y) ss priorReady tail
        (fun t ht => bounded t (List.mem_cons_of_mem _ ht)) newReads
      simpa only [NandGate.evalGates,runClipped,List.length_append,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.add_assoc,head] using final

theorem runNand_correct (net : NandNetlist) (inputs : List Nat) (base : Nat) (bits : Bits) (y : Nat → Rat)
    (inputWidth : inputs.length = net.inputs.length)
    (wireBound : ∀ next ∈ inputs, next < base)
    (topological : NandGate.topological net.inputs.length net.gates)
    (outputs : ∀ w ∈ net.outputs, w.inScope net.inputs.length net.gates.length)
    (readInputs : ∀ j (inside : j < inputs.length), y inputs[j] = bit (bits[j]?.getD false))
    (perturbed : List (AffineGate × Rat)) (agrees : perturbed.map Prod.fst = net.gates.map (embedNandGate inputs base))
    (bounded : ∀ stage ∈ perturbed, |stage.2| ≤ 1/2) :
    net.outputs.map (fun w => runClipped perturbed base y (nandWireAddress inputs base w)) =
      (net.eval bits).map bit := by
  have reads : ReadsNand inputs base bits [] y := by
    intro w scope
    cases w with
    | input j =>
      have fits : j < inputs.length := scope
      simpa [nandWireAddress,Wire.read,List.getElem?_eq_getElem fits] using readInputs j fits
    | gate _ => exact False.elim (Nat.not_lt_zero _ scope)
  have ready : NandReady inputs.length 0 net.gates :=
    nandReady_of_topological _ _ (inputWidth.symm ▸ topological)
  have result := runNand_reads inputs base bits [] y net.gates perturbed wireBound ready agrees bounded reads
  simp only [NandNetlist.eval,List.map_map]
  apply List.map_congr_left
  intro w member
  have scope := outputs w member
  rw [← inputWidth, ← show (NandGate.evalGates bits [] net.gates).length = net.gates.length by
    simpa using NandGate.evalGates_length bits [] net.gates] at scope
  exact result w scope

/-- The existing Boolean-to-NAND synthesis followed by clipped affine
embedding computes the Boolean outputs on every exact input address. -/
theorem runBooleanNetlist_correct (c : BooleanCircuit) (valid : c.valid = true)
    (positive : 0 < c.inputWidth) (inputs : List Nat) (base : Nat) (bits : Bits) (y : Nat → Rat)
    (inputWidth : inputs.length = c.inputWidth) (wireBound : ∀ next ∈ inputs, next < base)
    (readInputs : ∀ j (inside : j < inputs.length), y inputs[j] = bit (bits[j]?.getD false))
    (perturbed : List (AffineGate × Rat))
    (agrees : perturbed.map Prod.fst = c.assembleNandNetlist.gates.map (embedNandGate inputs base))
    (bounded : ∀ stage ∈ perturbed, |stage.2| ≤ 1/2) :
    c.assembleNandNetlist.outputs.map (fun w => runClipped perturbed base y (nandWireAddress inputs base w)) =
      (c.eval bits).map bit := by
  rw [assembleNandNetlist_eq] at agrees ⊢
  obtain ⟨topological,outputs⟩ := toNandNetlist_topological c positive valid
  rw [← toNandNetlist_correct c bits]
  exact runNand_correct c.toNandNetlist inputs base bits y inputWidth wireBound topological
    outputs readInputs perturbed agrees bounded

end TFNP.QuadraticKKT.Backpropagation
