import TFNP.Core.Branch

/-! # Tag and payload certificates for a typed sum encoding -/

namespace TFNP

open PTime PTime.Encoding PTime.TM

@[instance_reducible] def taggedEncoding {α β : Type} (a : BinaryEncoding α)
    (b : BinaryEncoding β) : BinaryEncoding (Sum α β) where
  encode
    | .inl x => true :: a.encode x
    | .inr x => false :: b.encode x
  encode_injective x y h := by
    cases x <;> cases y
    · exact congrArg Sum.inl (a.encode_injective (List.cons.inj h).2)
    · cases h
    · cases h
    · exact congrArg Sum.inr (b.encode_injective (List.cons.inj h).2)

namespace TaggedCertificate

def tag {α β : Type} : Sum α β → Bool
  | .inl _ => true
  | .inr _ => false

def left {α β : Type} (z : Sum α β) (positive : tag z = true) : α :=
  match z with
  | .inl x => x
  | .inr _ => False.elim (by cases positive)

def right {α β : Type} (z : Sum α β) (negative : tag z = false) : β :=
  match z with
  | .inl _ => False.elim (by cases negative)
  | .inr x => x

private def takeFirst : Raw.Streaming.Transducer Bool where
  initial := false
  next _ _ := true
  emit seen bit := if seen then [] else [bit]
  finish seen := if seen then [] else [false]
  blockBound := 1
  finishBound := 1
  emit_length := by intro seen bit; cases seen <;> simp
  finish_length := by intro seen; cases seen <;> simp

private def skipFirst : Raw.Streaming.Transducer Bool where
  initial := false
  next _ _ := true
  emit seen bit := if seen then [bit] else []
  blockBound := 1
  emit_length := by intro seen bit; cases seen <;> simp
  finish_length := by intro seen; rfl

private theorem takeFirst_translate (bits : Bits) :
    takeFirst.translate bits = [bits.headD false] := by
  have scan (bits : Bits) : takeFirst.scan true bits = (true, []) := by
    induction bits with
    | nil => rfl
    | cons b bits ih =>
      change ((takeFirst.scan true bits).1, [] ++ (takeFirst.scan true bits).2) = _
      rw [ih]
      rfl
  cases bits with
  | nil => rfl
  | cons b bits =>
    change ([b] ++ (takeFirst.scan true bits).2) ++
      takeFirst.finish (takeFirst.scan true bits).1 = [b]
    rw [scan]
    rfl

private theorem skipFirst_translate (bits : Bits) : skipFirst.translate bits = bits.tail := by
  have scan (bits : Bits) : (skipFirst.scan true bits).2 = bits := by
    induction bits with
    | nil => rfl
    | cons b bits ih =>
      change b :: (skipFirst.scan true bits).2 = b :: bits
      rw [ih]
  cases bits with
  | nil => rfl
  | cons b bits =>
    change (skipFirst.scan true bits).2 ++ [] = bits
    rw [List.append_nil, scan]

noncomputable def readTag {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    @Certificate (Sum α β) (fun _ => Bool) (taggedEncoding a b)
      (fun _ => boolBinaryEncoding) tag :=
  retypeCertificate takeFirst.certificate (fun x => (taggedEncoding a b).encode x)
    tag (fun _ => rfl) (fun x => by rw [takeFirst_translate]; cases x <;> rfl)

private theorem singleton_flatMap (bits : Bits) : bits.flatMap (fun b => [b]) = bits := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [ih]

noncomputable def injectLeft {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    @Certificate α (fun _ => Sum α β) a (fun _ => taggedEncoding a b) Sum.inl :=
  retypeCertificate (Raw.Substitution.certificate [true] (fun b => [b]) []) a.encode
    Sum.inl (fun _ => rfl) (fun x => by
      simp only [singleton_flatMap, List.append_nil, List.cons_append, List.nil_append]
      rfl)

noncomputable def injectRight {α β : Type} (a : BinaryEncoding α) (b : BinaryEncoding β) :
    @Certificate β (fun _ => Sum α β) b (fun _ => taggedEncoding a b) Sum.inr :=
  retypeCertificate (Raw.Substitution.certificate [false] (fun b => [b]) []) b.encode
    Sum.inr (fun _ => rfl) (fun x => by
      simp only [singleton_flatMap, List.append_nil, List.cons_append, List.nil_append]
      rfl)

noncomputable def readLeft {γ α β : Type} {c : BinaryEncoding γ} {a : BinaryEncoding α}
    {b : BinaryEncoding β} {f : γ → Sum α β}
    (cert : @Certificate γ (fun _ => Sum α β) c (fun _ => taggedEncoding a b) f) :
    @Certificate {x // tag (f x) = true} (fun _ => α)
      (restrictedEncoding c (fun x => tag (f x) = true)) (fun _ => a)
      (fun x => left (f x.val) x.property) :=
  retypeCertificate (skipFirst.certificate.comp (Raw.encodedOutput cert)) Subtype.val
    (fun x => left (f x.val) x.property) (fun _ => rfl) (fun x => by
      change a.encode (left (f x.val) x.property) =
        skipFirst.translate ((taggedEncoding a b).encode (f x.val))
      rw [skipFirst_translate]
      have pointwise (z : Sum α β) (h : tag z = true) :
          a.encode (left z h) = ((taggedEncoding a b).encode z).tail := by
        cases z with
        | inl y => rfl
        | inr y => cases h
      exact pointwise _ _)

noncomputable def readRight {γ α β : Type} {c : BinaryEncoding γ} {a : BinaryEncoding α}
    {b : BinaryEncoding β} {f : γ → Sum α β}
    (cert : @Certificate γ (fun _ => Sum α β) c (fun _ => taggedEncoding a b) f) :
    @Certificate {x // tag (f x) = false} (fun _ => β)
      (restrictedEncoding c (fun x => tag (f x) = false)) (fun _ => b)
      (fun x => right (f x.val) x.property) :=
  retypeCertificate (skipFirst.certificate.comp (Raw.encodedOutput cert)) Subtype.val
    (fun x => right (f x.val) x.property) (fun _ => rfl) (fun x => by
      change b.encode (right (f x.val) x.property) =
        skipFirst.translate ((taggedEncoding a b).encode (f x.val))
      rw [skipFirst_translate]
      have pointwise (z : Sum α β) (h : tag z = false) :
          b.encode (right z h) = ((taggedEncoding a b).encode z).tail := by
        cases z with
        | inl y => cases h
        | inr y => rfl
      exact pointwise _ _)

def dispatch {ι α β δ : Type} (yes : ι × α → δ) (no : ι × β → δ)
    (data : ι × Sum α β) : δ :=
  match data.2 with
  | .inl x => yes (data.1, x)
  | .inr x => no (data.1, x)

/-- Certify answer dispatch while retaining the original typed input in
both branches. -/
noncomputable def certifyDispatch {ι α β δ : Type} {i : BinaryEncoding ι}
    {a : BinaryEncoding α} {b : BinaryEncoding β} {d : BinaryEncoding δ}
    {f : ι × α → δ} {g : ι × β → δ}
    (yes : @Certificate (ι × α) (fun _ => δ) (pairEncoding i a) (fun _ => d) f)
    (no : @Certificate (ι × β) (fun _ => δ) (pairEncoding i b) (fun _ => d) g) :
    @Certificate (ι × Sum α β) (fun _ => δ) (pairEncoding i (taggedEncoding a b))
      (fun _ => d) (dispatch f g) := by
  let full := pairEncoding i (taggedEncoding a b)
  let output := PairCertificate.second i (taggedEncoding a b)
  let input := PairCertificate.first i (taggedEncoding a b)
  let inspect := (readTag a b).comp output
  apply branchCertificate inspect
  · let positive := restrictedEncoding full (fun data => tag data.2 = true)
    let keep : @Certificate _ (fun _ => ι) positive (fun _ => i) (fun x => x.val.1) :=
      retypeCertificate input Subtype.val (fun x => x.val.1) (fun _ => rfl) (fun _ => rfl)
    let action := yes.comp (PairCertificate.pair keep (readLeft output))
    apply retypeCertificate action id _ (fun _ => rfl)
    intro x
    have eq (original : ι) (z : Sum α β) (h : tag z = true) :
        dispatch f g (original, z) = f (original, left z h) := by
      cases z with
      | inl y => rfl
      | inr y => cases h
    rw [eq x.val.1 x.val.2 x.property]
    rfl
  · let negative := restrictedEncoding full (fun data => tag data.2 = false)
    let keep : @Certificate _ (fun _ => ι) negative (fun _ => i) (fun x => x.val.1) :=
      retypeCertificate input Subtype.val (fun x => x.val.1) (fun _ => rfl) (fun _ => rfl)
    let action := no.comp (PairCertificate.pair keep (readRight output))
    apply retypeCertificate action id _ (fun _ => rfl)
    intro x
    have eq (original : ι) (z : Sum α β) (h : tag z = false) :
        dispatch f g (original, z) = g (original, right z h) := by
      cases z with
      | inl y => cases h
      | inr y => rfl
    rw [eq x.val.1 x.val.2 x.property]
    rfl

end TaggedCertificate

end TFNP
