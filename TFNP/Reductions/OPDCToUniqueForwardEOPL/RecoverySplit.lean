import TFNP.Reductions.OPDCToUniqueForwardEOPL.Recovery

/-! # Separating the OPDC recovery query from its evaluation -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding

abbrev RecoveryInput := Instance × UniqueForwardEOPL.Answer
abbrev FrontierInput := Instance × Frontier
abbrev SearchResult := Except Answer FrontierStep
abbrev RecoveryOutput := Option Answer × (Instance × SearchResult)

def recoveryOverride : RecoveryInput → Option Answer
  | (x, a) =>
    if x.valid then
      match a with
      | .invalidInstance => some .invalidInstance
      | .endOrBadStep v => if v.headD false then none else some .invalidInstance
      | .overlappingPotentials v w => some (recoverOverlap x (decodeVertex x v) (decodeVertex x w))
    else some .invalidInstance

def recoveryQuery (input : RecoveryInput) : FrontierInput :=
  let (x, a) := input
  (x, match a with
    | .endOrBadStep v =>
      match decodeVertex x v with | .atFrontier f => f | _ => []
    | _ => [])

def evaluateFrontier (input : FrontierInput) : SearchResult := topAdvance input.1 input.2

def recoverInstance (input : RecoveryInput) : Instance := input.1

def chooseRecoveryAnswer (input : Option Answer × Answer) : Answer :=
  match input.1 with
  | some answer => answer
  | none => input.2

def finishSplitRecovery (input : RecoveryOutput) : Answer :=
  chooseRecoveryAnswer (input.1, finishRecovery input.2)

def recoverSplit (input : RecoveryInput) : Answer :=
  finishSplitRecovery (recoveryOverride input, (recoverInstance input, evaluateFrontier (recoveryQuery input)))

theorem recoverSplit_eq : recoverSplit = recover := by
  funext input
  obtain ⟨x, a⟩ := input
  by_cases valid : x.valid = true
  · cases a with
    | invalidInstance | overlappingPotentials =>
      simp [recoverSplit, finishSplitRecovery, chooseRecoveryAnswer, recoveryOverride, recover, prepareRecovery,
        finishRecovery, valid, endAnswer]
    | endOrBadStep v =>
      cases first : v.headD false <;> cases second : v.tail.headD false <;>
        simp only [recoverSplit, finishSplitRecovery, chooseRecoveryAnswer, recoveryOverride, recover, prepareRecovery, finishRecovery,
          valid, recoverInstance, recoveryQuery, evaluateFrontier, endOutcome, endAnswer, decodeVertex, first, second,
          Bool.false_eq_true, ↓reduceIte]
  · simp [recoverSplit, finishSplitRecovery, chooseRecoveryAnswer, recoveryOverride, recover, prepareRecovery,
      finishRecovery, valid, endAnswer]

end TFNP.OPDC.SliceWalk
