import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.MeteredSubdivision

/-! # Turn a finite represented ranked path graph into an EOPL search relation -/

namespace TFNP.EncodedGraph

open MeteredSubdivision

structure Representation (α : Type) where
  width : Nat
  encode : α → Bits
  decode : Bits → Option α
  encode_width : ∀ a, (encode a).length = width
  decode_encode : ∀ a, decode (encode a) = some a
  canonical : ∀ w a, decode w = some a → encode a = w

variable {α : Type}

def transition (g : PotentialGraph α) (rep : Representation α) (outgoing : Bool) (wires : Bits) : Bits :=
  match rep.decode wires with
  | none => wires
  | some a => (if outgoing then g.next a else g.prev a).elim wires rep.encode

def potential (g : PotentialGraph α) (rep : Representation α) (wires : Bits) : Nat :=
  ((rep.decode wires).map g.potential).getD 0

theorem transition_width (g : PotentialGraph α) (rep : Representation α) (outgoing : Bool)
    (w : Bits) (size : w.length = rep.width) : (transition g rep outgoing w).length = rep.width := by
  unfold transition
  cases rep.decode w with
  | none => exact size
  | some a =>
    change ((if outgoing then g.next a else g.prev a).elim w rep.encode).length = rep.width
    cases (if outgoing then g.next a else g.prev a) with
    | none => exact size
    | some b => exact rep.encode_width b

private theorem transition_edge (g : PotentialGraph α) (rep : Representation α) (outgoing : Bool)
    (a b : α) (edge : (if outgoing then g.next a else g.prev a) = some b) :
    transition g rep (!outgoing) (transition g rep outgoing (rep.encode a)) = rep.encode a := by
  have back : (if !outgoing then g.next b else g.prev b) = some a := by
    cases outgoing
    · exact (g.inv b a).mpr edge
    · exact (g.inv a b).mp edge
  simp only [transition,rep.decode_encode,edge,back,Option.elim_some]

private theorem transition_none (g : PotentialGraph α) (rep : Representation α) (outgoing : Bool)
    (a : α) (closed : (if outgoing then g.next a else g.prev a) = none) :
    transition g rep outgoing (rep.encode a) = rep.encode a := by
  simp only [transition,rep.decode_encode,closed,Option.elim_none]

theorem encodedBreak (g : PotentialGraph α) (rep : Representation α) (outgoing : Bool) (w : Bits)
    (fail : transition g rep (!outgoing) (transition g rep outgoing w) ≠ w) :
    ∃ a, w = rep.encode a ∧ (g.next a).isSome ≠ (g.prev a).isSome := by
  cases known : rep.decode w with
  | none => exact False.elim (fail (by simp [transition,known]))
  | some a =>
    have same := rep.canonical w a known
    have bad : transition g rep (!outgoing) (transition g rep outgoing (rep.encode a)) ≠ rep.encode a :=
      same.symm ▸ fail
    have blocked : (if outgoing then g.next a else g.prev a) = none := by
      cases edge : (if outgoing then g.next a else g.prev a) with
      | none => rfl
      | some b => exact (bad (transition_edge g rep outgoing a b edge)).elim
    have notBoth : (if !outgoing then g.next a else g.prev a) ≠ none := by
      intro back
      exact bad (by rw [transition_none g rep outgoing a blocked,transition_none g rep (!outgoing) a back])
    refine ⟨a,same.symm,?_⟩
    cases outgoing with
    | false =>
      change g.prev a = none at blocked
      change g.next a ≠ none at notBoth
      rw [blocked]
      cases next : g.next a with
      | none => exact (notBoth next).elim
      | some b => simp
    | true =>
      change g.next a = none at blocked
      change g.prev a ≠ none at notBoth
      rw [blocked]
      cases prev : g.prev a with
      | none => exact (notBoth prev).elim
      | some b => simp

theorem transition_increases (g : PotentialGraph α) (rep : Representation α) (w : Bits)
    (different : transition g rep true w ≠ w) : potential g rep w < potential g rep (transition g rep true w) := by
  cases seen : rep.decode w with
  | none => exact (different (by simp [transition,seen])).elim
  | some a =>
    cases edge : g.next a with
    | none => exact (different (by simp [transition,seen,edge])).elim
    | some b =>
      simpa only [transition,seen,↓reduceIte,edge,Option.elim_some,potential,rep.decode_encode,
        Option.map_some,Option.getD_some] using g.increase a b edge

theorem lineEndpoint (g : PotentialGraph α) (rep : Representation α) (src : α)
    (starts : g.prev src = none ∧ (g.next src).isSome = true) (y : EndOfPotentialLine.Instance)
    (valid : y.valid = true) (width : y.line.successor.inputWidth = rep.width) (origin : y.line.zero = rep.encode src)
    (next : ∀ w, w.length = rep.width → y.line.successor.eval w = transition g rep true w)
    (prev : ∀ w, w.length = rep.width → y.line.predecessor.eval w = transition g rep false w)
    (rankCorrect : ∀ w, w.length = rep.width → y.value w = potential g rep w)
    (answer : EndOfPotentialLine.Answer) (accepted : EndOfPotentialLine.IsSolution y answer) :
    ∃ w a, answer = .line w ∧ w = rep.encode a ∧ a ≠ src ∧ (g.next a).isSome ≠ (g.prev a).isSome := by
  have widthPreserved (w : Bits) (size : w.length = rep.width) (out : Bool) := transition_width g rep out w size
  cases answer with
  | invalidInstance => simp [EndOfPotentialLine.IsSolution,EndOfPotentialLine.check,valid] at accepted
  | potential w =>
    simp only [EndOfPotentialLine.IsSolution,EndOfPotentialLine.check,EndOfPotentialLine.Instance.badPotential,
      Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,decide_eq_true_eq] at accepted
    have size := accepted.1.2.trans width
    have other : transition g rep true w ≠ w := by rw [← next w size]; exact Ne.symm accepted.2.1.1
    have grows := transition_increases g rep w other
    have bound := accepted.2.2
    rw [next w size,rankCorrect _ (widthPreserved w size true),rankCorrect w size] at bound
    omega
  | line w =>
    simp only [EndOfPotentialLine.IsSolution,EndOfPotentialLine.check,EndOfLine.check,
      Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',beq_eq_false_iff_ne,Bool.or_eq_true] at accepted
    have size := accepted.2.1.2.trans width
    have other (outgoing : Bool) (unequal : w ≠ rep.encode src)
        (broken : transition g rep (!outgoing) (transition g rep outgoing w) ≠ w) :
        ∃ a, w = rep.encode a ∧ a ≠ src ∧ (g.next a).isSome ≠ (g.prev a).isSome := by
      obtain ⟨a,seen,degree⟩ := encodedBreak g rep outgoing w broken
      exact ⟨a,seen,fun h => unequal (h ▸ seen),degree⟩
    refine ⟨w,?_⟩
    have frame (recovered : ∃ a, w = rep.encode a ∧ a ≠ src ∧ (g.next a).isSome ≠ (g.prev a).isSome) :
        ∃ a, EndOfPotentialLine.Answer.line w = .line w ∧ w = rep.encode a ∧
          a ≠ src ∧ (g.next a).isSome ≠ (g.prev a).isSome := by
      obtain ⟨a,seen,other,degree⟩ := recovered
      exact ⟨a,rfl,seen,other,degree⟩
    rcases accepted.2.2 with backward | ⟨notStart,forward⟩
    · rw [next w size,prev _ (widthPreserved w size true)] at backward
      have unequal : w ≠ rep.encode src := by
        intro conflict
        cases edge : g.next src with
        | none => simp [edge] at starts
        | some b => exact backward (conflict.symm ▸ transition_edge g rep true src b edge)
      exact frame (other true unequal backward)
    · rw [prev w size,next _ (widthPreserved w size false)] at forward
      exact frame (other false (origin ▸ notStart) forward)

end TFNP.EncodedGraph
