import TFNP.Core.Definitions

/-!
# Identity and composition

Independently compiled reductions compose using the framed internal pair
encoding. The composed machine runs the component certificates on the
encoded instance and answer without recompiling their source functions.
-/

namespace TFNP

open PTime PTime.Encoding
open PTime.TM PTime.TM.Raw

namespace PairCertificate

noncomputable def first {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    @Certificate (α × β) (fun _ => α) (pairEncoding a b) (fun _ => a) Prod.fst :=
  retypeCertificate (PairBits.scanner true false).certificate
    (fun x => (pairEncoding a b).encode x) Prod.fst (fun _ => rfl) fun x => by
      rw [pairEncoding_encode, PairBits.translate_frame]
      simp
      rfl

noncomputable def second {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    @Certificate (α × β) (fun _ => β) (pairEncoding a b) (fun _ => b) Prod.snd :=
  retypeCertificate (PairBits.scanner false true).certificate
    (fun x => (pairEncoding a b).encode x) Prod.snd (fun _ => rfl) fun x => by
      rw [pairEncoding_encode, PairBits.translate_frame]
      simp
      rfl

private noncomputable def framed : Raw.Certificate frame := by
  have eqn (bits : Bits) : frame bits = [] ++ bits.flatMap (fun b => [true, b]) ++ [false] := by
    induction bits with
    | nil => rfl
    | cons bit rest ih => simp [frame, ih]
  exact retypeCertificate (Substitution.certificate [] (fun b => [true, b]) [false])
    id frame (fun _ => rfl) eqn

/-- Run both certificates on the same input and write the two outputs in the
framed pair format. -/
noncomputable def pair {α β γ : Type}
    {a : BinaryEncoding α} {b : BinaryEncoding β} {c : BinaryEncoding γ}
    {f : α → β} {g : α → γ}
    (left : @Certificate α (fun _ => β) a (fun _ => b) f)
    (right : @Certificate α (fun _ => γ) a (fun _ => c) g) :
    @Certificate α (fun _ => β × γ) a (fun _ => pairEncoding b c)
      (fun x => (f x, g x)) := by
  let firstOut : @Certificate α (fun _ => TFNP.Bits) a (fun _ => Raw.encoding)
      (fun x => frame (b.encode (f x))) := framed.comp (Raw.encodedOutput left)
  let leftMachine := @Certificate.machine _ _ a (fun _ => Raw.encoding) _ firstOut
  let rightMachine := @Certificate.machine _ _ a (fun _ => c) _ right
  let leftTime := @Certificate.time _ _ a (fun _ => Raw.encoding) _ firstOut
  let rightTime := @Certificate.time _ _ a (fun _ => c) _ right
  let machine := leftMachine.concatenate rightMachine
  let bound := ((leftTime.add leftTime).add rightTime).add (.constant 2)
  apply certificateOfCode (encIn := a) (encOut := pairEncoding b c)
    _ (machineCode machine) bound
  intro x
  simp only [machineCode_eq]
  have leftRun := @Certificate.correct _ _ a (fun _ => Raw.encoding) _ firstOut x
  have rightRun := @Certificate.correct _ _ a (fun _ => c) _ right x
  have h := leftRun.concatenate rightRun
  refine ⟨_, ⟨h.1, h.2.1.mono ?_, h.2.2⟩⟩
  simp only [bound, Nat.two_mul]
  exact PolynomialBound.add_le (PolynomialBound.add_le
    (PolynomialBound.add_le (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_refl _)) (by simp)

end PairCertificate

namespace Reduction

/-- Package a recovery function compiled using PTime's derived pair encoding. -/
def ofCompiled {A B : Problem}
    (map : A.Instance → B.Instance) (recover : A.Instance × B.Answer → A.Answer)
    (mapCert : Certified A.encoding B.encoding map)
    (input : PairInput A.encoding B.answerEncoding)
    (recoverCert : Certified input.encoding A.answerEncoding recover)
    (correct : ∀ x z, B.IsSolution (map x) z → A.IsSolution x (recover (x, z))) :
    Reduction A B where
  map := map
  recover := recover
  map_certified := mapCert
  recover_certified := recoverCert.elim fun cert => ⟨input.adapt cert⟩
  correct := correct

/-- Reduce a search problem to itself, returning the supplied answer. -/
def identity (A : Problem) : Reduction A A where
  map := id
  recover := Prod.snd
  map_certified := ⟨Certificate.identity A.encoding⟩
  recover_certified := ⟨PairCertificate.second A.encoding A.answerEncoding⟩
  correct _ _ h := h

/-- `second.comp first` applies `first`, then `second`. -/
def comp {A B C : Problem} (second : Reduction B C) (first : Reduction A B) : Reduction A C where
  map := second.map ∘ first.map
  recover p := first.recover (p.1, second.recover (first.map p.1, p.2))
  map_certified := first.map_certified.elim fun c => second.map_certified.elim fun d => ⟨d.comp c⟩
  recover_certified := by
    obtain ⟨f⟩ := first.map_certified
    obtain ⟨g⟩ := first.recover_certified
    obtain ⟨h⟩ := second.recover_certified
    let x := PairCertificate.first A.encoding C.answerEncoding
    let z := PairCertificate.second A.encoding C.answerEncoding
    exact ⟨g.comp (PairCertificate.pair x (h.comp (PairCertificate.pair (f.comp x) z)))⟩
  correct x z h := first.correct _ _ (second.correct _ _ h)

@[simp] theorem comp_map {A B C : Problem} (second : Reduction B C) (first : Reduction A B)
    (x : A.Instance) : (second.comp first).map x = second.map (first.map x) := rfl

@[simp] theorem comp_recover {A B C : Problem} (second : Reduction B C) (first : Reduction A B)
    (x : A.Instance) (z : C.Answer) :
    (second.comp first).recover (x, z) = first.recover (x, second.recover (first.map x, z)) := rfl

end Reduction

theorem searchReduction_refl (A : Problem) : A ≤ₛ A := ⟨Reduction.identity A⟩

theorem searchReduction_trans {A B C : Problem} (first : A ≤ₛ B) (second : B ≤ₛ C) : A ≤ₛ C :=
  first.elim fun r => second.elim fun s => ⟨s.comp r⟩

end TFNP
