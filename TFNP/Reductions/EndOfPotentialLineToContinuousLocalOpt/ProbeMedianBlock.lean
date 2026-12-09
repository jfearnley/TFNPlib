import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeMedian
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Sort

/-! # Read the median from the existing arithmetic sorting network -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def medianProbePin (block : SortBlock) : Nat := block.pins[2]?.getD 0

private theorem sortedFive_middle (xs : List Rat) (width : xs.length = 5)
    (sorted : xs.Pairwise fun a b => b ≤ a) (q : Rat) (matchCount : 3 ≤ xs.count q) :
    xs[2]? = some q := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,tail⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons,List.length_nil] at width; omega)
  change some c = some q
  congr 1
  obtain ⟨head,afterA⟩ := List.pairwise_cons.mp sorted
  obtain ⟨second,afterB⟩ := List.pairwise_cons.mp afterA
  obtain ⟨third,_⟩ := List.pairwise_cons.mp afterB
  rcases lt_trichotomy c q with low | same | high
  · have cd : d ≤ c := third d (by simp)
    have ce : e ≤ c := third e (by simp)
    have dMiss := beq_eq_false_iff_ne.mpr (ne_of_lt (cd.trans_lt low))
    have eMiss := beq_eq_false_iff_ne.mpr (ne_of_lt (ce.trans_lt low))
    simp only [List.count_cons,List.count_nil,beq_eq_false_iff_ne.mpr (ne_of_lt low),dMiss,eMiss,
      Bool.false_eq_true,↓reduceIte,Nat.add_zero] at matchCount
    split at matchCount <;> split at matchCount <;> omega
  · exact same
  · have ac : c ≤ a := head c (by simp)
    have bc : c ≤ b := second c (by simp)
    have aMiss := beq_eq_false_iff_ne.mpr (ne_of_gt (high.trans_le ac))
    have bMiss := beq_eq_false_iff_ne.mpr (ne_of_gt (high.trans_le bc))
    simp only [List.count_cons,List.count_nil,beq_eq_false_iff_ne.mpr (ne_of_gt high),aMiss,bMiss,
      Bool.false_eq_true,↓reduceIte,Nat.add_zero] at matchCount
    split at matchCount <;> split at matchCount <;> omega

theorem medianProbePin_bound (ports base : Nat) (pins : List Nat) (width : pins.length = 5)
    (available : ∀ i ∈ pins, i < base) :
    medianProbePin (sortNetwork (base,pins)) < base+20 := by
  let block := sortNetwork (base,pins)
  have wiring := sortNetwork_wiring ports base pins available
  have room : 2 < block.pins.length := by rw [sortNetwork_pinCount,width]; decide
  have last : block.next = base+20 := by rw [sortNetwork_next,sortNetwork_gateCount,width]
  have earlier := wiring.bound block.pins[2] (List.getElem_mem room)
  change block.pins[2] < block.next at earlier
  change block.pins[2]?.getD 0 < base+20
  simpa only [List.getElem?_eq_getElem room,Option.getD_some,last] using earlier

theorem medianProbe_evaluated {ports values : Nat → ℚ} (base : Nat) (pins : List Nat) (samples : Fin 5 → ℚ)
    (mapped : pins.map values = List.ofFn samples)
    (steps : Evaluated ports values base (sortNetwork (base,pins)).gates)
    (answer : ℚ) (good : Finset (Fin 5)) (majority : 3 ≤ good.card)
    (sound : ∀ i ∈ good, samples i = answer) :
    values (medianProbePin (sortNetwork (base,pins))) = answer := by
  let block := sortNetwork (base,pins)
  have width : pins.length = 5 := by
    have count := congrArg List.length mapped
    simpa only [List.length_map,List.length_ofFn] using count
  have outputWidth : block.pins.length = 5 := (sortNetwork_pinCount base pins).trans width
  have there : 2 < block.pins.length := by rw [outputWidth]; decide
  have count := probeValues_count samples answer good majority sound
  obtain ⟨perm,order⟩ := sortNetwork_correct ports values base pins steps
  rw [← mapped,← perm.count_eq] at count
  have atMedian := sortedFive_middle (block.pins.map values) (by rw [List.length_map,outputWidth]) order answer count
  simp only [List.getElem?_map,List.getElem?_eq_getElem there,Option.map_some,Option.some.injEq] at atMedian
  change values (block.pins[2]?.getD 0) = answer
  simpa only [List.getElem?_eq_getElem there,Option.getD_some] using atMedian

end TFNP.MeteredSubdivision
