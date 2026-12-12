import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MedianLayout

/-! # Exact evaluation of the median circuit with independent offsets -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa

private def readTriple (inputs : List Nat) (t : Nat × Nat × Nat) : List Nat :=
  [inputs[t.1]?.getD 0,inputs[t.2.1]?.getD 0,inputs[t.2.2]?.getD 0]

private theorem readMedianTriple (inputs : List Nat) (j : Fin 10) :
    readTriple inputs (medianTriple j) = (medianTripleProbes j).map (fun p => inputs[p.val]?.getD 0) := by
  have coords : ∀ i : Fin 10, ([(medianTriple i).1,(medianTriple i).2.1,(medianTriple i).2.2].map (· % 5)) =
      [(medianTriple i).1,(medianTriple i).2.1,(medianTriple i).2.2] := by decide
  let raw := [(medianTriple j).1,(medianTriple j).2.1,(medianTriple j).2.2]
  change raw.map (fun k => inputs[k]?.getD 0) = (medianTripleProbes j).map (fun p => inputs[p.val]?.getD 0)
  rw [← show raw.map (· % 5) = raw from coords j,List.map_map]
  rfl

private theorem inputEarlier (inputs : List Nat) (base index : Nat) (positive : 0 < base)
    (earlier : ∀ i ∈ inputs, i < base) : inputs[index]?.getD 0 < base := by
  by_cases h : index < inputs.length
  · rw [List.getElem?_eq_getElem h,Option.getD_some]
    exact earlier _ (List.getElem_mem h)
  · rwa [List.getElem?_eq_none (le_of_not_gt h),Option.getD_none]

private theorem readTriple_values (inputs : List Nat) (v : Nat → Rat) (j : Fin 10)
    (corrections : List Rat) (length : corrections.length = 3) :
    List.zipWith (fun i e => v i+e) (readTriple inputs (medianTriple j)) corrections =
      (medianTripleProbes j).map (fun p => v (inputs[p.val]?.getD 0)+corrections[medianProbeIndex j p]?.getD 0) := by
  rw [readMedianTriple]
  have probesLen : (medianTripleProbes j).length = 3 := rfl
  apply List.ext_getElem
  · simp only [List.length_zipWith,List.length_map,probesLen,length,min_self]
  · intro k h₁ h₂
    have fit : k < corrections.length := List.lt_length_right_of_zipWith h₁
    have rank : k < 3 := by rwa [length] at fit
    have idx : medianProbeIndex j ((medianTripleProbes j)[k]'(by rw [probesLen]; exact rank)) = k :=
      medianProbeIndex_at j ⟨k,rank⟩
    simp only [List.getElem_zipWith,List.getElem_map,idx,List.getElem?_eq_getElem fit,Option.getD_some]

private theorem medianTripleBlock_exact (inputs : List Nat) (v offset : Nat → Rat) (base : Nat)
    (j : Fin 10) (noise : Rat)
    (range : ∀ k : Probe, 1/4-noise ≤ v (inputs[k.val]?.getD 0) ∧
      v (inputs[k.val]?.getD 0) ≤ 3/4+noise)
    (bounded : ∀ k, |offset k| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset base (medianTripleBlock inputs (medianTriple j) base).gates) :
    let t := medianTripleSet j
    let correction := comparisonLeafOffsets false offset base 2
    v (medianTripleBlock inputs (medianTriple j) base).output =
      t.val.inf' (probeTriple_nonempty t.val t.property)
        (fun p => v (inputs[p.val]?.getD 0)+correction[medianProbeIndex j p]?.getD 0) := by
  let t := medianTripleSet j
  let correction := comparisonLeafOffsets false offset base 2
  let values := fun p : Probe => v (inputs[p.val]?.getD 0)+correction[medianProbeIndex j p]?.getD 0
  let leaves := readTriple inputs (medianTriple j)
  have lLength : leaves.length = 3 := rfl
  have compare : compareBlock false base (leaves.headD 0) (leaves.drop 1) = medianTripleBlock inputs (medianTriple j) base := rfl
  have rangeAt : ∀ k ∈ leaves, 1/4-noise ≤ v k ∧ v k ≤ 3/4+noise := by
    intro k mem
    change k ∈ readTriple inputs (medianTriple j) at mem
    rw [readMedianTriple] at mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact range a
  have eq := compareBlock_leaf_extremum false v offset base leaves (fun h => by simp [h] at lLength)
    (1/4-noise) (3/4+noise) noise rangeAt
    (by rw [lLength]; norm_num; linarith only [small]) (by rw [lLength]; norm_num; linarith only [small])
    bounded (by linarith only [small]) (compare.symm ▸ steps)
  dsimp only at eq
  simp only [Bool.false_eq_true,↓reduceIte,lLength,compare] at eq
  change (List.zipWith (fun i e => v i+e) (readTriple inputs (medianTriple j)) correction).min? =
    some (v (medianTripleBlock inputs (medianTriple j) base).output) at eq
  rw [readTriple_values inputs v j correction (comparisonLeafOffsets_length ..)] at eq
  have other : ((medianTripleProbes j).map values).min? =
      some (t.val.inf' (probeTriple_nonempty t.val t.property) values) := by
    apply List.min?_eq_some_iff.mpr
    obtain ⟨p,mem,atMin⟩ := Finset.exists_mem_eq_inf' (probeTriple_nonempty t.val t.property) values
    have present : p ∈ medianTripleProbes j := List.mem_toFinset.mp mem
    exact ⟨List.mem_map.mpr ⟨p,present,atMin.symm⟩,fun w present => by
      obtain ⟨a,aMem,rfl⟩ := List.mem_map.mp present
      exact Finset.inf'_le _ (List.mem_toFinset.mpr aMem)⟩
  exact Option.some.inj (eq.symm.trans other)

private theorem inf'_add_offset {α : Type} (s : Finset α) (nonempty : s.Nonempty)
    (v : α → Rat) (offset : Rat) :
    s.inf' nonempty v+offset = s.inf' nonempty (fun a => v a+offset) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun a ha => add_le_add_left (Finset.inf'_le v ha) _)
  · obtain ⟨a,member,value⟩ := Finset.exists_mem_eq_inf' nonempty v
    rw [value]
    exact Finset.inf'_le _ member

private theorem finRange_zip_values {α β γ : Type} (n : Nat) (f : Fin n → α) (g : α → β → γ)
    (offsets : List β) (default : β) (length : offsets.length = n) :
    List.zipWith g ((List.finRange n).map f) offsets =
      (List.finRange n).map (fun j => g (f j) (offsets[j.val]?.getD default)) := by
  apply List.ext_getElem
  · simp only [List.length_zipWith,List.length_map,List.length_finRange,length,min_self]
  · intro j jl jr
    have fit : j < offsets.length := List.lt_length_right_of_zipWith jl
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_finRange,Fin.val_cast,List.getElem?_eq_getElem fit,Option.getD_some]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem probeMedianBlock_exact (inputs : List Nat) (base : Nat) (v offset : Nat → Rat) (noise : Rat)
    (basePositive : 0 < base) (earlier : ∀ j ∈ inputs, j < base)
    (range : ∀ k : Probe, 1/4-noise ≤ v (inputs[k.val]?.getD 0) ∧
      v (inputs[k.val]?.getD 0) ≤ 3/4+noise)
    (bounded : ∀ k, |offset k| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset base (probeMedianBlock base inputs).gates) :
    v (probeMedianBlock base inputs).output =
      probeMedian (fun p => v (inputs[p.val]?.getD 0)) (medianOffsets offset base) := by
  let plan := medianTripleSchedule inputs base
  let bank := plan.1.flatMap (fun s => s.block.gates)
  let runs := plan.1.map (fun s => s.block.output)
  let pick := compareBlock true (base+40) (runs.headD 0) (runs.drop 1)
  have shape : probeMedianBlock base inputs = ⟨bank++pick.gates,pick.next,pick.output⟩ := by
    have fold := scheduleBlocks_fold (medianTripleBlock inputs) triples ([],base,[])
    change (let branch := triples.foldl (fun state item =>
      let b := medianTripleBlock inputs item state.2.1
      (state.1++b.gates,b.next,state.2.2++[b.output])) ([],base,[])
      let choose := maxBlock branch.2.1 (branch.2.2.headD 0) (branch.2.2.drop 1)
      (⟨branch.1++choose.gates,choose.next,choose.output⟩ : ClippedBlock)) = _
    have folded : triples.foldl (fun state item =>
      let b := medianTripleBlock inputs item state.2.1
      (state.1++b.gates,b.next,state.2.2++[b.output])) ([],base,[]) = (bank,plan.2,runs) := fold
    rw [folded]
    have scheduleEnd : plan.2 = base+40 := medianTripleSchedule_end inputs base
    dsimp only
    rw [scheduleEnd]
    rfl
  rw [shape] at steps ⊢
  obtain ⟨parts,finish⟩ := steps.split
  have ready (t : Nat × Nat × Nat) (_ : t ∈ triples) (start : Nat) (later : base ≤ start) :
      BlockReady start (medianTripleBlock inputs t start) :=
    compareBlock_valid false start (inputs[t.1]?.getD 0) [inputs[t.2.1]?.getD 0,inputs[t.2.2]?.getD 0]
      ((inputEarlier inputs base t.1 basePositive earlier).trans_le later) (fun w mem => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl
        · exact (inputEarlier inputs base t.2.1 basePositive earlier).trans_le later
        · exact (inputEarlier inputs base t.2.2 basePositive earlier).trans_le later)
  have next := scheduleBlocks_next (medianTripleBlock inputs) triples base ready
  change plan.2 = base+bank.length at next
  rw [show plan.2 = base+40 from medianTripleSchedule_end inputs base] at next
  rw [← next] at finish
  have eqs := scheduleBlocks_equations (medianTripleBlock inputs) triples base v offset ready parts
  change ∀ p ∈ plan.1, GateEquations v offset p.start p.block.gates at eqs
  have layout := medianTripleSchedule_layout inputs base
  change plan.1 = _ at layout
  rw [layout] at eqs
  let position := fun j : Fin 10 => base+j.val*4
  let output := fun j : Fin 10 => (medianTripleBlock inputs (medianTriple j) (position j)).output
  let correction := fun j => comparisonLeafOffsets false offset (position j) 2
  let contribution := fun j : Fin 10 => (medianTripleSet j).val.inf'
    (probeTriple_nonempty (medianTripleSet j).val (medianTripleSet j).property)
    (fun p => v (inputs[p.val]?.getD 0)+(correction j)[medianProbeIndex j p]?.getD 0)
  have tripleEq (j : Fin 10) : v (output j) = contribution j :=
    medianTripleBlock_exact inputs v offset (position j) j noise range bounded small
      (eqs _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
  have runEq : runs = (List.finRange 10).map output := by
    dsimp only [runs]
    rw [layout,List.map_map]
    rfl
  have runLen : runs.length = 10 := by rw [runEq,List.length_map,List.length_finRange]
  have margin (g : Nat) (present : g ∈ runs) : 1/4-5*noise ≤ v g ∧ v g ≤ 3/4+5*noise := by
    rw [runEq] at present
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp present
    rw [tripleEq]
    obtain ⟨p,member,hit⟩ := Finset.exists_mem_eq_inf'
      (probeTriple_nonempty (medianTripleSet j).val (medianTripleSet j).property)
      (fun p => v (inputs[p.val]?.getD 0)+(correction j)[medianProbeIndex j p]?.getD 0)
    change contribution j = _ at hit
    rw [hit]
    have rank : medianProbeIndex j p < (correction j).length := by
      dsimp only [correction]
      rw [comparisonLeafOffsets_length]
      exact medianProbeIndex_bound j p member
    have r := comparisonLeafOffsets_bound false offset (position j) 2 noise bounded
      (correction j)[medianProbeIndex j p] (List.getElem_mem rank)
    rw [List.getElem?_eq_getElem rank,Option.getD_some]
    norm_num at r
    exact ⟨by linarith only [(range p).1,(abs_le.mp r).1],by linarith only [(range p).2,(abs_le.mp r).2]⟩
  have final := compareBlock_leaf_extremum true v offset (base+40) runs (fun h => by simp [h] at runLen)
    (1/4-5*noise) (3/4+5*noise) noise margin
    (by rw [runLen]; norm_num; linarith only [small]) (by rw [runLen]; norm_num; linarith only [small])
    bounded (by linarith only [small]) finish
  dsimp only at final
  simp only [↓reduceIte,runLen] at final
  let outer := comparisonLeafOffsets true offset (base+40) 9
  change (List.zipWith (fun j e => v j+e) runs outer).max? = some (v pick.output) at final
  rw [runEq,finRange_zip_values 10 output (fun j e => v j+e) outer 0 (comparisonLeafOffsets_length ..)] at final
  let tValue := fun t : ProbeTriple => t.val.inf' (probeTriple_nonempty t.val t.property)
    (fun p => v (inputs[p.val]?.getD 0)+medianOffsets offset base t p)
  have term (j : Fin 10) : v (output j)+outer[j.val]?.getD 0 = tValue (medianTripleSet j) := by
    rw [tripleEq]
    change (medianTripleSet j).val.inf' _ _+_ = _
    rw [inf'_add_offset]
    congr 1
    funext p
    simp only [medianOffsets,medianTripleIndex_left,correction,position,outer]
    ring
  have maxEq : ((List.finRange 10).map (fun j => tValue (medianTripleSet j))).max? =
      some (probeMedian (fun p => v (inputs[p.val]?.getD 0)) (medianOffsets offset base)) := by
    apply List.max?_eq_some_iff.mpr
    obtain ⟨t,_,h⟩ := Finset.exists_mem_eq_sup' probeTriples_nonempty.attach tValue
    exact ⟨List.mem_map.mpr ⟨medianTripleIndex t,List.mem_finRange _,by rw [medianTripleIndex_right]; exact h.symm⟩,
      fun val member => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
        exact Finset.le_sup' tValue (Finset.mem_attach _ _)⟩
  simp only [term] at final
  exact Option.some.inj (final.symm.trans maxEq)

end TFNP.QuadraticKKT.Backpropagation
