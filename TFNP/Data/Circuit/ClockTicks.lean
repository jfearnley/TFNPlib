import TFNP.Core.Composition
import PTime.Compile

/-!
# Unary polynomial clocks for circuit construction

A clock's coefficient and degree are fixed by its PTime certificate.
Each growth stage multiplies the unary length by the input length plus
one. This follows the clock construction in NPHardness.
-/

namespace TFNP.CircuitClock

open PTime PTime.Encoding PTime.TM

abbrev ClockData := List Unit × List Unit
ptime_encoding axisEncoding : List Unit
ptime_encoding clockEncoding : ClockData

private def seed (bound : List Unit) : ClockData := (bound,[])
private def addTick (clock : ClockData) : ClockData := (clock.1,() :: clock.2)
private def grow (clock : ClockData) : ClockData :=
  (clock.1,clock.2 ++ clock.1.flatMap (fun _ => clock.2))

private def takeClock (clock : ClockData) : List Unit := clock.2

ptime_compile seed
ptime_compile addTick
ptime_compile grow
ptime_compile takeClock

private noncomputable def repeatCertificate {α : Type} {enc : BinaryEncoding α}
    {f : α → α} (certificate : @Certificate α (fun _ => α) enc (fun _ => enc) f) :
    (n : Nat) → @Certificate α (fun _ => α) enc (fun _ => enc) (f^[n])
  | 0 => Certificate.identity enc
  | n+1 =>
    retypeCertificate (certificate.comp (repeatCertificate certificate n)) id (f^[n+1])
      (fun _ => rfl) (fun x => congrArg enc.encode (Function.iterate_succ_apply' f n x))

def ticks (time : PolynomialBound) (axes : List Unit) : List Unit :=
  takeClock ((grow^[time.degree]) ((addTick^[time.coefficient]) (seed axes)))

noncomputable def ticksCertificate (time : PolynomialBound) :
    @Certificate (List Unit) (fun _ => List Unit) axisEncoding (fun _ => axisEncoding) (ticks time) :=
  takeClock_tm_certificate.comp ((repeatCertificate grow_tm_certificate time.degree).comp
    ((repeatCertificate addTick_tm_certificate time.coefficient).comp seed_tm_certificate))

private theorem addTick_length (n : Nat) (x : ClockData) :
    ((addTick^[n]) x).1 = x.1 ∧ ((addTick^[n]) x).2.length = n+x.2.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [addTick,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

private theorem growth (x : ClockData) :
    (grow x).2.length = x.2.length*(x.1.length+1) := by
  simp [grow,List.length_flatMap,List.sum_replicate,Nat.mul_add,Nat.mul_comm,Nat.add_comm]

private theorem grow_length (n : Nat) (x : ClockData) :
    ((grow^[n]) x).1 = x.1 ∧ ((grow^[n]) x).2.length = x.2.length*(x.1.length+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · exact ih.1
    · rw [growth,ih.1,ih.2,pow_succ,Nat.mul_assoc]

@[simp] theorem ticks_length (time : PolynomialBound) (axes : List Unit) :
    (ticks time axes).length = time.eval axes.length := by
  unfold ticks takeClock
  rw [(grow_length _ _).2,(addTick_length _ _).1,(addTick_length _ _).2]
  rfl

end TFNP.CircuitClock
