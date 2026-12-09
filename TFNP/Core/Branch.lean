import TFNP.Core.Composition
import PTime.TM.Conditional

/-!
# Conditional execution on typed encodings

A test certificate selects a branch. Each branch is certified only on the
subset of inputs for which it is selected. The executable machine rewinds
the input before running the selected branch.
-/

namespace TFNP

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime
open Turing MultiTapeTM

@[instance_reducible] def restrictedEncoding {α : Type} (a : BinaryEncoding α) (p : α → Prop) :
    BinaryEncoding {x // p x} where
  encode x := a.encode x.val
  encode_injective _ _ h := Subtype.ext (a.encode_injective h)

/-- A polynomial-time Boolean test followed by a certificate on the
selected typed subset. -/
noncomputable def branchCertificate {α β : Type} {a : BinaryEncoding α} {b : BinaryEncoding β}
    {test : α → Bool} {f : α → β}
    (checker : @Certificate α (fun _ => Bool) a (fun _ => boolBinaryEncoding) test)
    (yes : @Certificate {x // test x = true} (fun _ => β)
      (restrictedEncoding a (fun x => test x = true)) (fun _ => b) (fun x => f x.val))
    (no : @Certificate {x // test x = false} (fun _ => β)
      (restrictedEncoding a (fun x => test x = false)) (fun _ => b) (fun x => f x.val)) :
    @Certificate α (fun _ => β) a (fun _ => b) f := by
  letI : BinaryEncoding α := a
  letI : BinaryEncoding β := b
  letI : BinaryEncoding {x // test x = true} := restrictedEncoding a _
  letI : BinaryEncoding {x // test x = false} := restrictedEncoding a _
  let cy := machineCode yes.machine
  let cn := machineCode no.machine
  let positive := liftCode (cy.embed (Fin.castAddEmb no.workTapes))
    (Sum.inl : Fin yes.states → Sum (Fin yes.states) (Fin no.states))
    (Sum.elim id (fun _ => cy.entry))
  let negative := liftCode (cn.embed (Fin.natAddEmb yes.workTapes))
    (Sum.inr : Fin no.states → Sum (Fin yes.states) (Fin no.states))
    (Sum.elim (fun _ => cn.entry) id)
  let dispatch := fun test : Bool => if test then positive else negative
  let bound := (checker.time.add (PolynomialBound.input.add (.constant 2))).add (yes.time.add no.time)
  apply certificateOfCode (encIn := a) (encOut := b) f
    (Conditional.code (machineCode checker.machine) dispatch) bound
  intro x
  have checked := checker.correct x
  change checker.machine.ComputesInTimeAndSpace (a.encode x) [test x]
    (checker.time.eval (a.encode x).length) (checker.space.eval (a.encode x).length) at checked
  let n := (a.encode x).length
  have selected : ∃ cells, (dispatch (test x)).machine.ComputesInTimeAndSpace
      (a.encode x) (b.encode (f x)) ((yes.time.add no.time).eval n) cells := by
    cases h : test x with
    | true =>
      have run := yes.correct ⟨x, h⟩
      change yes.machine.ComputesInTimeAndSpace (a.encode x) (b.encode (f x))
        (yes.time.eval n) (yes.space.eval n) at run
      have codeRun : cy.machine.ComputesInTimeAndSpace (a.encode x) (b.encode (f x))
          (yes.time.eval n) (yes.space.eval n) := by simpa only [cy, machineCode_eq] using run
      have lifted := computes_lift _ (Sum.inl : Fin yes.states → Sum (Fin yes.states) (Fin no.states))
        (Sum.elim id (fun _ => cy.entry)) (fun _ => rfl)
        (computes_embed cy (Fin.castAddEmb no.workTapes) codeRun)
      change positive.machine.ComputesInTimeAndSpace _ _ _ _ at lifted
      refine ⟨_, lifted.1, lifted.2.1.mono ?_, lifted.2.2⟩
      exact (Nat.le_add_right _ _).trans (PolynomialBound.add_bound yes.time no.time _)
    | false =>
      have run := no.correct ⟨x, h⟩
      change no.machine.ComputesInTimeAndSpace (a.encode x) (b.encode (f x))
        (no.time.eval n) (no.space.eval n) at run
      have codeRun : cn.machine.ComputesInTimeAndSpace (a.encode x) (b.encode (f x))
          (no.time.eval n) (no.space.eval n) := by simpa only [cn, machineCode_eq] using run
      have lifted := computes_lift _ (Sum.inr : Fin no.states → Sum (Fin yes.states) (Fin no.states))
        (Sum.elim (fun _ => cn.entry) id) (fun _ => rfl)
        (computes_embed cn (Fin.natAddEmb yes.workTapes) codeRun)
      change negative.machine.ComputesInTimeAndSpace _ _ _ _ at lifted
      refine ⟨_, lifted.1, lifted.2.1.mono ?_, lifted.2.2⟩
      exact (Nat.le_add_left _ _).trans (PolynomialBound.add_bound yes.time no.time _)
  obtain ⟨cells, selected⟩ := selected
  have finished := Conditional.computes (machineCode checker.machine) dispatch
    (by simpa only [machineCode_eq] using checked) selected
  refine ⟨_, finished.1, finished.2.1.mono ?_, finished.2.2⟩
  apply PolynomialBound.add_le
  · apply PolynomialBound.add_le (Nat.le_refl _)
    exact PolynomialBound.add_le (PolynomialBound.input_bound _) (by simp)
  · exact Nat.le_refl _

end TFNP
