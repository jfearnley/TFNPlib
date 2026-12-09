import TFNP.Data.Circuit.MachineBitLayout
import TFNP.Data.Circuit.WireProjection

/-! # Wire offsets for machine configuration banks -/

namespace TFNP.MachineWindow

open BooleanCircuit

structure Shape where
  input : List Unit
  states : List Unit
  tapes : List Unit
  clock : List Unit
  deriving PTime.Encoding.BinaryEncoding

def Shape.statePorts (s : Shape) : List Unit := () :: s.states
def Shape.inputHeadPorts (s : Shape) : List Unit := () :: () :: s.input
def Shape.workHeadPorts (s : Shape) : List Unit := () :: s.clock ++ s.clock
def Shape.outputHeadPorts (s : Shape) : List Unit := () :: s.clock

def Shape.stateStart (s : Shape) : Nat := s.input.length
def Shape.inputHeadStart (s : Shape) : Nat := s.stateStart + s.statePorts.length
def Shape.workHeadStart (s : Shape) (t : Nat) : Nat :=
  s.inputHeadStart + s.inputHeadPorts.length + (3*s.workHeadPorts.length)*t
def Shape.workPresentStart (s : Shape) (t : Nat) : Nat := s.workHeadStart t + s.workHeadPorts.length
def Shape.workDataStart (s : Shape) (t : Nat) : Nat := s.workPresentStart t + s.workHeadPorts.length
def Shape.outputHeadStart (s : Shape) : Nat := s.workHeadStart s.tapes.length
def Shape.outputDataStart (s : Shape) : Nat := s.outputHeadStart + s.outputHeadPorts.length

def Shape.ports (s : Shape) : List Unit :=
  s.input ++ s.statePorts ++ s.inputHeadPorts ++
    (s.tapes.flatMap fun _ => s.workHeadPorts ++ s.workHeadPorts ++ s.workHeadPorts) ++
    s.outputHeadPorts ++ s.clock

theorem Shape.workWidth (s : Shape) : s.workHeadPorts.length = 2*s.clock.length+1 := by
  simp only [Shape.workHeadPorts,List.length_append,List.length_cons,Nat.two_mul]
  omega

theorem Shape.stateWidth (s : Shape) : s.statePorts.length = s.states.length+1 := rfl

theorem Shape.inputsWidth (s : Shape) : s.inputHeadPorts.length = s.input.length+2 := rfl

theorem Shape.outputHeadWidth (s : Shape) : s.outputHeadPorts.length = s.clock.length+1 := rfl

private theorem repeated_length (axes block : List Unit) :
    (axes.flatMap fun _ => block).length = axes.length*block.length := by
  induction axes with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem Shape.ports_size (s : Shape) :
    s.ports.length = layoutWidth s.input.length s.states.length s.tapes.length s.clock.length := by
  have triple (n : Nat) : n+n+n = 3*n := by omega
  simp only [Shape.ports,layoutWidth,List.length_append,repeated_length,Shape.stateWidth,Shape.inputsWidth,
    Shape.workWidth,Shape.outputHeadWidth,triple]

theorem Shape.output_start_bound (s : Shape) : s.outputDataStart+s.clock.length = s.ports.length := by
  simp only [Shape.outputDataStart,Shape.outputHeadStart,Shape.workHeadStart,Shape.inputHeadStart,
    Shape.stateStart,Shape.ports_size,layoutWidth,Shape.stateWidth,Shape.inputsWidth,Shape.workWidth,
    Shape.outputHeadWidth]
  rw [Nat.mul_comm (3*(2*s.clock.length+1))]

theorem Shape.workData_bound (s : Shape) (t : Nat) (within : t < s.tapes.length) :
    s.workDataStart t + s.workHeadPorts.length ≤ s.outputHeadStart := by
  have increase := Nat.mul_le_mul_left (3*s.workHeadPorts.length) (Nat.succ_le_of_lt within)
  have addOne : (3*s.workHeadPorts.length)*(t+1) =
      (3*s.workHeadPorts.length)*t + s.workHeadPorts.length+s.workHeadPorts.length+s.workHeadPorts.length := by
    rw [Nat.mul_succ]
    omega
  rw [addOne] at increase
  unfold Shape.workDataStart Shape.workPresentStart Shape.outputHeadStart Shape.workHeadStart
  omega

theorem Shape.outputHead_bound (s : Shape) : s.outputHeadStart+s.outputHeadPorts.length ≤ s.ports.length := by
  rw [← s.output_start_bound, Shape.outputDataStart]
  exact Nat.le_add_right ..

theorem Shape.workHead_bound (s : Shape) (t : Nat) (within : t < s.tapes.length) :
    s.workHeadStart t + s.workHeadPorts.length ≤ s.ports.length := by
  have flow := s.workData_bound t within
  have out := s.outputHead_bound
  unfold Shape.workDataStart Shape.workPresentStart at flow
  omega

ptime_compile Shape.ports

end TFNP.MachineWindow
