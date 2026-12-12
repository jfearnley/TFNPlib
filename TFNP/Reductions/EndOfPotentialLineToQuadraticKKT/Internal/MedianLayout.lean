import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockSchedule
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ComparisonLeaves
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeThresholds

/-! # Layout and leaf offsets of the ten-triple median circuit -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa

def medianTriple (index : Fin 10) : Nat × Nat × Nat := triples[index.val]'(by exact index.isLt)

def medianTripleProbes (index : Fin 10) : List Probe :=
  [(medianTriple index).1,(medianTriple index).2.1,(medianTriple index).2.2].map (fun n => ⟨n%5,Nat.mod_lt _ (by decide)⟩)

def medianTripleSet (index : Fin 10) : ProbeTriple :=
  ⟨(medianTripleProbes index).toFinset,by
    have check : ∀ i : Fin 10, (medianTripleProbes i).toFinset ∈ probeTriples := by decide
    exact check index⟩

noncomputable def medianTripleIndex (t : ProbeTriple) : Fin 10 :=
  (show ∃ j : Fin 10, medianTripleSet j = t from (by decide :
    ∀ a : ProbeTriple, ∃ j : Fin 10, medianTripleSet j = a) t).choose

theorem medianTripleIndex_right (t : ProbeTriple) : medianTripleSet (medianTripleIndex t) = t :=
  Exists.choose_spec (show ∃ j : Fin 10, medianTripleSet j = t from (by decide :
    ∀ a : ProbeTriple, ∃ j : Fin 10, medianTripleSet j = a) t)

theorem medianTripleIndex_left (j : Fin 10) : medianTripleIndex (medianTripleSet j) = j := by
  have injective : ∀ a b : Fin 10, medianTripleSet a = medianTripleSet b → a = b := by decide
  exact injective _ _ (medianTripleIndex_right _)

def medianProbeIndex (index : Fin 10) (probe : Probe) : Nat :=
  (medianTripleProbes index).idxOf probe

theorem medianProbeIndex_bound (index : Fin 10) (probe : Probe) (member : probe ∈ (medianTripleSet index).val) :
    medianProbeIndex index probe < 3 := by
  have check : ∀ (i : Fin 10) (p : Probe), p ∈ (medianTripleSet i).val → medianProbeIndex i p < 3 := by decide
  exact check index probe member

theorem medianProbeIndex_at (index : Fin 10) (rank : Fin 3) :
    medianProbeIndex index ((medianTripleProbes index)[rank.val]'(by exact rank.isLt)) = rank.val := by
  have check : ∀ (i : Fin 10) (r : Fin 3),
      medianProbeIndex i ((medianTripleProbes i)[r.val]'(by exact r.isLt)) = r.val := by decide
  exact check index rank

def medianTripleBlock (inputs : List Nat) (t : Nat × Nat × Nat) (base : Nat) : ClippedBlock :=
  minBlock base (inputs[t.1]?.getD 0) [inputs[t.2.1]?.getD 0,inputs[t.2.2]?.getD 0]

def medianTripleSchedule (inputs : List Nat) (base : Nat) : List (ScheduledBlock (Nat × Nat × Nat)) × Nat :=
  scheduleBlocks (medianTripleBlock inputs) triples base

theorem medianTripleBlock_next (inputs : List Nat) (t : Nat × Nat × Nat) (base : Nat) :
    (medianTripleBlock inputs t base).next = base+4 := by
  change (compareBlock false base _ [_ ,_]).next = _
  rw [compareBlock_next]
  rfl

theorem medianTripleSchedule_layout (inputs : List Nat) (base : Nat) :
    (medianTripleSchedule inputs base).1 =
      (List.finRange 10).map (fun j => ⟨medianTriple j,base+j.val*4,medianTripleBlock inputs (medianTriple j) (base+j.val*4)⟩) := by
  rw [medianTripleSchedule,scheduleBlocks_uniform _ _ _ 4 (fun t _ start => medianTripleBlock_next inputs t start)]
  rfl

theorem medianTripleSchedule_end (inputs : List Nat) (base : Nat) :
    (medianTripleSchedule inputs base).2 = base+40 := by
  have eq (items : List (Nat × Nat × Nat)) (start : Nat) :
      (scheduleBlocks (medianTripleBlock inputs) items start).2 = start+4*items.length := by
    induction items generalizing start with
    | nil => simp [scheduleBlocks]
    | cons t rest ih =>
      simp only [scheduleBlocks,medianTripleBlock_next,ih,List.length_cons]
      omega
  exact eq triples base

noncomputable def medianOffsets (offset : Nat → Rat) (base : Nat) (t : ProbeTriple) (probe : Probe) : Rat :=
  let j := medianTripleIndex t
  let local' := comparisonLeafOffsets false offset (base+j.val*4) 2
  let global' := comparisonLeafOffsets true offset (base+40) 9
  (local'[medianProbeIndex j probe]?.getD 0)+(global'[j.val]?.getD 0)

theorem medianOffsets_abs_le (offset : Nat → Rat) (base : Nat) (t : ProbeTriple) (probe : Probe) (noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) (member : probe ∈ t.val) :
    |medianOffsets offset base t probe| ≤ 22*noise := by
  let j := medianTripleIndex t
  let local' := comparisonLeafOffsets false offset (base+j.val*4) 2
  let global' := comparisonLeafOffsets true offset (base+40) 9
  have localFits : medianProbeIndex j probe < local'.length := by
    change medianProbeIndex j probe < (comparisonLeafOffsets false offset (base+j.val*4) 2).length
    rw [comparisonLeafOffsets_length]
    apply medianProbeIndex_bound
    change probe ∈ (medianTripleSet (medianTripleIndex t)).val
    rwa [medianTripleIndex_right]
  have globalFits : j.val < global'.length := by
    change j.val < (comparisonLeafOffsets true offset (base+40) 9).length
    rw [comparisonLeafOffsets_length]
    exact j.isLt
  change |local'[medianProbeIndex j probe]?.getD 0+global'[j.val]?.getD 0| ≤ _
  rw [List.getElem?_eq_getElem localFits,List.getElem?_eq_getElem globalFits,Option.getD_some,Option.getD_some]
  have a := comparisonLeafOffsets_bound false offset (base+j.val*4) 2 noise bounded
    local'[medianProbeIndex j probe] (List.getElem_mem localFits)
  have b := comparisonLeafOffsets_bound true offset (base+40) 9 noise bounded global'[j.val] (List.getElem_mem globalFits)
  norm_num at a b
  linarith only [abs_add_le local'[medianProbeIndex j probe] global'[j.val],a,b]

end TFNP.QuadraticKKT.Backpropagation
