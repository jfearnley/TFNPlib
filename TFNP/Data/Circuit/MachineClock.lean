import TFNP.Data.Circuit.MachineBitLayout
import PTime.TM.CodeCertificate

/-!
# Running finite machine windows up to a certified clock

The transition stops changing a halted configuration. Running the
window for the full time bound therefore returns the same output as
the computation certified by PTime.
-/

namespace TFNP.MachineWindow

open Turing PTime PTime.Encoding PTime.TM PTime.TM.Runtime

theorem Window.run_clock {k : Nat} {States : Type} (code : Code k States) (input output : Bits)
    (clock space radius : Nat) (fits : clock ≤ radius)
    (computation : code.machine.ComputesInTimeAndSpace input output clock space) :
    (((Window.step code)^[clock]) (Window.init code.entry input radius)).output = output := by
  obtain ⟨fuel,halted,written⟩ := computation.1
  have onTime : (code.machine.runFrom (code.machine.initCfg input) clock).Halted :=
    computation.2.1 (MultiTapeNTM.ComputationPath.ofDeterministic code.machine input clock) (Nat.le_refl _)
  have converged : code.machine.runFrom (code.machine.initCfg input) clock =
      code.machine.runFrom (code.machine.initCfg input) fuel :=
    (code.machine.runFrom_eq_of_halt _ (Nat.le_max_left _ _) onTime).symm.trans
      (code.machine.runFrom_eq_of_halt _ (Nat.le_max_right _ _) halted)
  have windowEq := Window.run_cfg code input radius clock fits
  rw [Code.run_eq] at windowEq
  exact (congrArg Cfg.output windowEq).trans ((congrArg Cfg.output converged).trans written)

noncomputable def certificateCode {α β : Type} {inEnc : BinaryEncoding α} {outEnc : BinaryEncoding β}
    {f : α → β} (cert : @Certificate α (fun _ => β) inEnc (fun _ => outEnc) f) :
    Code cert.workTapes (Fin cert.states) :=
  machineCode cert.machine

theorem Window.run_certificate {α β : Type} {inEnc : BinaryEncoding α} {outEnc : BinaryEncoding β}
    {f : α → β} (cert : @Certificate α (fun _ => β) inEnc (fun _ => outEnc) f) (x : α) :
    let input := inEnc.encode x
    let clock := cert.time.eval input.length
    let code := certificateCode cert
    (((Window.step code)^[clock]) (Window.init code.entry input clock)).output =
      outEnc.encode (f x) := by
  apply Window.run_clock _ _ _ _ (cert.space.eval (inEnc.encode x).length) _ le_rfl
  rw [certificateCode, machineCode_eq]
  exact cert.correct x

end TFNP.MachineWindow
