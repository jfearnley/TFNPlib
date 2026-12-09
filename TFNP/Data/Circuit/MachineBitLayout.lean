import TFNP.Data.Circuit.HeadRouting
import TFNP.Data.Circuit.MachineDispatch

/-!
# Fixed-length wires for a finite machine window

The original input is followed by the state and the input head. Each
work tape has a head bank and two symbol banks, which distinguish a
blank from a stored Boolean. The last two banks record the output head
and the output bits.
-/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime BooleanCircuit

theorem moveInputPos_eq_slideHead {n : Nat} (head : Fin (n+2)) (move : SignType) :
    moveInputPos head move = slideHead head move := by
  apply Fin.ext
  unfold moveInputPos slideHead
  dsimp only
  split
  · rename_i bounded
    exact (Nat.min_eq_right (show _ ≤ n+1 by omega)).symm
  · rename_i beyond
    exact (Nat.min_eq_left (show n+1 ≤ _ by omega)).symm

def Window.observation {k states r : Nat} {input : Bits} (w : Window k (Fin states) input r) :
    Observation k states :=
  (w.state,w.cfg.inputSymbol,fun t => w.cells t (w.heads t))

theorem Window.apply_idle {k states r : Nat} {input : Bits} (w : Window k (Fin states) input r)
    (halted : w.state = none) : w.apply idleAction = w := by
  have moveZero (head : Fin (2*r+1)) : slideHead head 0 = head := by
    apply Fin.ext
    change min (2*r) ((head.val : Int) + (0 : SignType).cast).toNat = head.val
    have fit : head.val ≤ 2*r := by have h := head.isLt; omega
    simp [SignType.cast, fit]
  cases w with
  | mk q i h cells output =>
    simp only at halted
    subst q
    simp only [Window.apply,idleAction,moveInputPos_zero,moveZero,Option.toList_none,List.append_nil]

theorem Window.step_action {k states r : Nat} {input : Bits} (code : Code k (Fin states))
    (w : Window k (Fin states) input r) :
    w.step code = w.apply (observedAction code w.observation) := by
  unfold Window.step observedAction Window.observation
  dsimp only
  cases q : w.state
  · exact (w.apply_idle q).symm
  · rfl

def tapeBits {width : Nat} (head : Fin width) (cells : Fin width → Option Bool) : Bits :=
  oneHot width head.val ++ List.ofFn (fun i => (cells i).isSome) ++
    List.ofFn (fun i => (cells i).getD false)

theorem tapeBits_length {width : Nat} (head : Fin width) (cells : Fin width → Option Bool) :
    (tapeBits head cells).length = 3*width := by
  simp only [tapeBits,List.length_append,oneHot_length,List.length_ofFn]
  omega

def layoutWidth (input states tapes radius : Nat) : Nat :=
  input + (states+1) + (input+2) + tapes*(3*(2*radius+1)) + (radius+1) + radius

def Window.encode {k states radius : Nat} {input : Bits} (w : Window k (Fin states) input radius) : Bits :=
  input ++ stateBits w.state ++ oneHot (input.length+2) w.inputPos.val ++
    ((List.finRange k).flatMap fun t => tapeBits (w.heads t) (w.cells t)) ++
    oneHot (radius+1) w.output.length ++ fitBits (List.replicate radius ()) w.output

private theorem flatMap_fixed {α β : Type} (xs : List α) (f : α → List β) (width : Nat)
    (length : ∀ x, (f x).length = width) :
    (xs.flatMap f).length = xs.length*width := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,length,ih,Nat.succ_mul,Nat.add_comm]

theorem Window.encode_length {k states radius : Nat} {input : Bits}
    (w : Window k (Fin states) input radius) :
    w.encode.length = layoutWidth input.length states k radius := by
  rw [Window.encode]
  simp only [layoutWidth,stateBits,List.length_append,oneHot_length,fitBits_length,List.length_replicate]
  rw [flatMap_fixed _ _ _ (fun _ => tapeBits_length ..),List.length_finRange]

theorem Window.dispatch_observation {k states radius : Nat} {input : Bits}
    (code : Code k (Fin states)) (w : Window k (Fin states) input radius) :
    w.step code = w.apply (observedAction code w.observation) ∧
      (machineDispatch code).eval (observationBits w.observation) = actionBits (observedAction code w.observation) :=
  ⟨w.step_action code,(machineDispatch_correct code w.observation).2.2.2⟩

end TFNP.MachineWindow
