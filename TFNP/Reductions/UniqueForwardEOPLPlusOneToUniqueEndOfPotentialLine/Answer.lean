import TFNP.Problems.UniqueEndOfPotentialLine
import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.PebbleWires

/-! # Reading forward-line answers from the pebble wires -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding UniqueForwardEOPL

def recover (input : Instance × UniqueEndOfPotentialLine.Answer) : Answer :=
  let (x, answer) := input
  if !x.valid then .invalidInstance else
  match answer with
  | .inherited (.line bits) =>
    let v := decodeVertex x bits
    match forwardAnswer x v with
    | .invalidInstance => backwardAnswer x v
    | .endOrBadStep w => .endOrBadStep w
    | .overlappingPotentials u w => .overlappingPotentials u w
  | .overlappingPotentials u v => overlapAnswer (decodeVertex x u) (decodeVertex x v)
  | _ => .invalidInstance

private theorem canonical_injective (x : Instance) {a b : Bits}
    (aOK : wireVertex x a = true) (bOK : wireVertex x b = true)
    (same : decodeVertex x a = decodeVertex x b) : a = b := by
  have ea := beq_iff_eq.mp (Bool.and_eq_true_iff.mp aOK).2
  have eb := beq_iff_eq.mp (Bool.and_eq_true_iff.mp bOK).2
  exact ea.symm.trans ((congrArg (encodeVertex x) same).trans eb)

private theorem wireMismatch (x : Instance) (valid : x.valid = true) {bits : Bits} (backwards : Bool)
    (bad : wireStep (x, !backwards, wireStep (x, backwards, bits)) ≠ bits) :
    (if backwards then successor x (predecessor x (decodeVertex x bits))
      else predecessor x (successor x (decodeVertex x bits))) ≠ decodeVertex x bits := by
  have canonical : wireVertex x bits = true := by
    by_contra h
    exact bad (by rw [wireStep_notCanonical x backwards h, wireStep_notCanonical x (!backwards) h])
  have once := wireVertex_step x valid backwards canonical
  have twice := wireVertex_step x valid (!backwards) once
  intro same
  apply bad
  apply canonical_injective x twice canonical
  rw [decode_wireStep x valid (!backwards) once, decode_wireStep x valid backwards canonical]
  cases backwards <;> exact same

theorem wireLine_answer {x : Instance} (valid : x.valid = true) (bits : Bits)
    (bad : wireStep (x, true, wireStep (x, false, bits)) ≠ bits ∨
      (bits ≠ zeroWires x ∧ wireStep (x, false, wireStep (x, true, bits)) ≠ bits)) :
    IsSolution true x (recover (x, .inherited (.line bits))) := by
  by_cases forward : wireStep (x, true, wireStep (x, false, bits)) = bits
  · obtain ⟨nonzero, backwards⟩ := bad.resolve_left (fun no => no forward)
    have canonical : wireVertex x bits = true := by
      by_contra h
      exact backwards (by rw [wireStep_notCanonical x true h, wireStep_notCanonical x false h])
    have notSource : decodeVertex x bits ≠ .source := by
      intro root
      have encoded := beq_iff_eq.mp (Bool.and_eq_true_iff.mp canonical).2
      rw [root] at encoded
      exact nonzero encoded.symm
    have badPred := wireMismatch x valid true backwards
    have answer := badPredecessor_answer valid _ notSource badPred
    cases v : decodeVertex x bits with
    | source => exact (notSource v).elim
    | atTime c =>
      rw [v] at badPred answer
      by_cases good : c.check x = true
      · have correct := advance_correct valid good
        cases step : advance x c with
        | ok next => simpa [recover, valid, v, forwardAnswer, step] using answer
        | error a =>
          have checked : IsSolution true x a := by simpa only [step] using correct
          cases a with
          | invalidInstance => simp [IsSolution, checkWith, valid] at checked
          | endOrBadStep _ => simpa [recover, valid, v, forwardAnswer, step] using checked
          | overlappingPotentials _ _ => simpa [recover, valid, v, forwardAnswer, step] using checked
      · simp [successor, predecessor, good] at badPred
  · have answer := badSuccessor_answer valid _ (wireMismatch x valid false forward)
    cases h : forwardAnswer x (decodeVertex x bits) with
    | invalidInstance => simp [h, IsSolution, checkWith, valid] at answer
    | endOrBadStep _ => simpa [recover, valid, h] using answer
    | overlappingPotentials _ _ => simpa [recover, valid, h] using answer

private theorem active_decode {x : Instance} (valid : x.valid = true) {bits : Bits}
    (active : wireStep (x, false, bits) ≠ bits) : successor x (decodeVertex x bits) ≠ decodeVertex x bits := by
  intro stays
  have canonical := (active_checked x valid active).1
  have encoded := beq_iff_eq.mp (Bool.and_eq_true_iff.mp canonical).2
  exact active (by simpa only [Bool.false_eq_true, ↓reduceIte, stays, encoded] using
    wireStep_canonical x valid false canonical)

theorem wireRank_increments {x : Instance} (valid : x.valid = true) {bits : Bits}
    (active : wireStep (x, false, bits) ≠ bits) :
    LocalOpt.unsigned (wireRank (x, wireStep (x, false, bits))) = LocalOpt.unsigned (wireRank (x, bits)) + 1 := by
  obtain ⟨canonical, checked⟩ := active_checked x valid active
  obtain ⟨next, result, nextOK⟩ := successor_configuration valid (active_decode valid active)
  have forward := decode_wireStep x valid false canonical
  change decodeVertex x (wireStep (x, false, bits)) = successor x (decodeVertex x bits) at forward
  have checkedAfter (c : Configuration) (eq : decodeVertex x (wireStep (x, false, bits)) = .atTime c) :
      c.check x = true := by
    rw [forward, result] at eq
    exact (Vertex.atTime.inj eq) ▸ nextOK
  rw [wireRank_value x checkedAfter, wireRank_value x checked, forward]
  exact successor_potential valid (active_decode valid active)

theorem wireOverlap_answer {x : Instance} (valid : x.valid = true) {u v : Bits}
    (activeU : wireStep (x, false, u) ≠ u) (activeV : wireStep (x, false, v) ≠ v) (diff : u ≠ v)
    (overlap : LocalOpt.unsigned (wireRank (x, u)) = LocalOpt.unsigned (wireRank (x, v)) ∨
      (LocalOpt.unsigned (wireRank (x, u)) < LocalOpt.unsigned (wireRank (x, v)) ∧
        LocalOpt.unsigned (wireRank (x, v)) < LocalOpt.unsigned (wireRank (x, wireStep (x, false, u))))) :
    IsSolution true x (recover (x, .overlappingPotentials u v)) := by
  have increments := wireRank_increments valid activeU
  have equal : LocalOpt.unsigned (wireRank (x, u)) = LocalOpt.unsigned (wireRank (x, v)) := by
    rcases overlap with eq | inside
    · exact eq
    · omega
  have ⟨cu, hu⟩ := active_checked x valid activeU
  have ⟨cv, hv⟩ := active_checked x valid activeV
  rw [wireRank_value x hu, wireRank_value x hv] at equal
  have decodedDistinct : decodeVertex x u ≠ decodeVertex x v := fun same =>
    diff (canonical_injective x cu cv same)
  have answer := overlapAnswer_correct valid (active_decode valid activeU) (active_decode valid activeV) decodedDistinct equal
  simpa [recover, valid] using answer

end TFNP.ForwardLinePebbling
