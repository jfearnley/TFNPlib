import PTime.TM.Raw.Streaming
import PTime.TM.Raw.Substitution
import PTime.TM.Composition
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.Concatenate

/-!
# Encodings and certificates

Reductions operate on typed instances and answers. Encodings specify the
machine interface and the size measure for each operation.
-/

namespace TFNP

open PTime
open PTime.Encoding (BinaryEncoding)

abbrev Bits := TM.Raw.Bits

abbrev Certified {α β : Type} (source : BinaryEncoding α) (target : BinaryEncoding β)
    (f : α → β) : Prop :=
  Nonempty (@TM.Certificate α (fun _ => β) source (fun _ => target) f)

/-- Convert a framed pair of encoded values to the compiler-selected input format. -/
structure PairInput {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) where
  encoding : BinaryEncoding (α × β)
  assemble : Bits → Bits
  certified : Nonempty (TM.Raw.Certificate assemble)
  agrees : ∀ x y, assemble (Encoding.frame (a.encode x) ++ b.encode y) = encoding.encode (x, y)

namespace PairBits

/-- Read the framed prefix and return the first encoded field. -/
def first (bits : Bits) : Bits :=
  match bits with
  | true :: b :: rest => b :: first rest
  | _ => []

/-- Skip the framed prefix and return the second encoded field. -/
def second (bits : Bits) : Bits :=
  match bits with
  | true :: _ :: rest => second rest
  | false :: rest => rest
  | _ => []

@[simp] theorem first_frame (a b : Bits) : first (Encoding.frame a ++ b) = a := by
  induction a with
  | nil => rfl
  | cons head tail ih => simpa [Encoding.frame, first] using congrArg (List.cons head) ih

@[simp] theorem second_frame (a b : Bits) : second (Encoding.frame a ++ b) = b := by
  induction a with
  | nil => rfl
  | cons head tail ih => simpa [Encoding.frame, second] using ih

end PairBits

/-- The internal pair encoding frames the first field and keeps the second
field's encoding intact. -/
@[instance_reducible] def pairEncoding {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    BinaryEncoding (α × β) where
  encode x := Encoding.frame (a.encode x.1) ++ b.encode x.2
  encode_injective := by
    intro x y h
    apply Prod.ext
    · exact a.encode_injective (by simpa using congrArg PairBits.first h)
    · exact b.encode_injective (by simpa using congrArg PairBits.second h)

@[simp] theorem pairEncoding_encode {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β)
    (x : α × β) :
    (pairEncoding a b).encode x = Encoding.frame (a.encode x.1) ++ b.encode x.2 := rfl

namespace PairBits

open TM TM.Raw

/-- A single left-to-right scan of a framed pair. -/
inductive Phase
  | header | payload | suffix
  deriving DecidableEq

instance : Fintype Phase where
  elems := {.header, .payload, .suffix}
  complete phase := by cases phase <;> simp

def scanner (head tail : Bool) (headerBits : Bits := []) : Streaming.Transducer Phase where
  initial := .header
  preword := headerBits
  next
    | .header, true => .payload
    | .header, false => .suffix
    | .payload, _ => .header
    | .suffix, _ => .suffix
  emit
    | .header, _ => []
    | .payload, b => if head then [b] else []
    | .suffix, b => if tail then [b] else []
  blockBound := 1
  emit_length := by intro phase bit; cases head <;> cases tail <;> cases phase <;> cases bit <;> decide
  finish_length := by intro phase; rfl

private theorem scan_suffix (head tail : Bool) (headerBits bits : Bits) :
    ((scanner head tail headerBits).scan .suffix bits).2 = if tail then bits else [] := by
  induction bits with
  | nil => cases tail <;> rfl
  | cons bit rest ih => cases tail <;> simp_all [Streaming.Transducer.scan, scanner]

theorem translate_frame (head tail : Bool) (headerBits a b : Bits) :
    (scanner head tail headerBits).translate (Encoding.frame a ++ b) =
      headerBits ++ (if head then a else []) ++ (if tail then b else []) := by
  have scan : ∀ xs, ((scanner head tail headerBits).scan .header (Encoding.frame xs ++ b)).2 =
      (if head then xs else []) ++ (if tail then b else []) := by
    intro xs
    induction xs with
    | nil =>
      simpa [Encoding.frame, Streaming.Transducer.scan, scanner] using scan_suffix head tail headerBits b
    | cons bit xs ih =>
      change (if head then [bit] else []) ++
        ((scanner head tail headerBits).scan .header (Encoding.frame xs ++ b)).2 = _
      rw [ih]
      cases head <;> rfl
  change headerBits ++ ((scanner head tail headerBits).scan .header (Encoding.frame a ++ b)).2 ++ [] = _
  rw [List.append_nil, scan, List.append_assoc]

end PairBits

open TM in
/-- Retype a machine using pointwise input and output encoding equations. -/
def retypeCertificate {α β γ δ : Type}
    {a : BinaryEncoding α} {b : BinaryEncoding β}
    {c : BinaryEncoding γ} {d : BinaryEncoding δ} {f : α → β}
    (cert : @Certificate α (fun _ => β) a (fun _ => b) f)
    (view : γ → α) (g : γ → δ)
    (input : ∀ x, c.encode x = a.encode (view x))
    (output : ∀ x, d.encode (g x) = b.encode (f (view x))) :
    @Certificate γ (fun _ => δ) c (fun _ => d) g where
  workTapes := cert.workTapes
  states := cert.states
  machine := cert.machine
  time := cert.time
  space := cert.space
  correct x := by
    rw [input x, output x]
    exact cert.correct (view x)

namespace PairInput

open TM TM.Raw

/-- Turn a compiler-selected input format into a certificate on the internal
framed pair format. -/
noncomputable def adapt {α β γ : Type} {a : BinaryEncoding α} {b : BinaryEncoding β}
    {c : BinaryEncoding γ} (input : PairInput a b) {f : α × β → γ}
    (cert : @Certificate (α × β) (fun _ => γ) input.encoding (fun _ => c) f) :
    @Certificate (α × β) (fun _ => γ) (pairEncoding a b) (fun _ => c) f :=
  cert.comp (retypeCertificate (Classical.choice input.certified)
    (fun x => (pairEncoding a b).encode x) id (fun _ => rfl) fun x =>
      (input.agrees x.1 x.2).symm)

/-- The ordinary derived pair format has one constructor tag followed by
the two field encodings. -/
def ofCanonical {α β : Type} {a : BinaryEncoding α} {b : BinaryEncoding β}
    (enc : BinaryEncoding (α × β))
    (fields : ∀ x y, enc.encode (x, y) = false :: (a.encode x ++ b.encode y)) :
    PairInput a b where
  encoding := enc
  assemble := (PairBits.scanner true true [false]).translate
  certified := ⟨(PairBits.scanner true true [false]).certificate⟩
  agrees x y := by rw [PairBits.translate_frame, fields]; rfl

end PairInput

end TFNP
