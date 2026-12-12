import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ComparisonEvaluation
import Mathlib.Data.Finset.Lattice.Fold

/-! # Read a comparator block as the extremum of shifted input leaves -/

namespace TFNP.QuadraticKKT.Backpropagation

noncomputable def comparisonLeafOffsets (largest : Bool) (offset : Nat → Rat) (base count : Nat) : List Rat :=
  let eps := comparisonOffsets largest offset base count
  eps.1::eps.2

theorem comparisonLeafOffsets_length (largest : Bool) (offset : Nat → Rat) (base count : Nat) :
    (comparisonLeafOffsets largest offset base count).length = count+1 := by
  simp only [comparisonLeafOffsets,List.length_cons,comparisonOffsets_length]

theorem comparisonLeafOffsets_bound (largest : Bool) (offset : Nat → Rat) (base count : Nat) (noise : Rat)
    (bounded : ∀ i, |offset i| ≤ noise) :
    ∀ e ∈ comparisonLeafOffsets largest offset base count, |e| ≤ 2*noise*count := by
  obtain ⟨head,tail⟩ := comparisonOffsets_bounded largest offset base count noise bounded
  intro e mem
  rcases List.mem_cons.mp mem with rfl | rem
  · exact head
  · exact tail e rem

theorem compareBlock_leaf_extremum (largest : Bool) (v offset : Nat → Rat) (base : Nat)
    (inputs : List Nat) (nonempty : inputs ≠ []) (lo hi noise : Rat)
    (range : ∀ j ∈ inputs, lo ≤ v j ∧ v j ≤ hi)
    (lower : 1/8+2*noise*(inputs.length-1 : Nat) ≤ lo)
    (upper : hi+2*noise*(inputs.length-1 : Nat) ≤ 7/8)
    (bounded : ∀ j, |offset j| ≤ noise) (noiseSmall : noise ≤ 1/32)
    (steps : GateEquations v offset base (compareBlock largest base (inputs.headD 0) (inputs.drop 1)).gates) :
    let leaves := List.zipWith (fun j e => v j+e) inputs (comparisonLeafOffsets largest offset base (inputs.length-1))
    (if largest then leaves.max? else leaves.min?) =
      some (v (compareBlock largest base (inputs.headD 0) (inputs.drop 1)).output) := by
  cases inputs with
  | nil => exact False.elim (nonempty rfl)
  | cons first rest =>
    have eq := compareBlock_evaluated largest v offset base first rest lo hi noise
      (range first List.mem_cons_self) (fun j m => range j (List.mem_cons_of_mem _ m))
      (by simpa only [List.length_cons,Nat.add_sub_cancel] using lower)
      (by simpa only [List.length_cons,Nat.add_sub_cancel] using upper) bounded noiseSmall steps
    cases largest
    · simp only [List.length_cons,Nat.add_sub_cancel,comparisonLeafOffsets,List.zipWith_cons_cons,
        Bool.false_eq_true,↓reduceIte,List.headD_cons,List.drop_succ_cons,List.drop_zero,List.min?_cons']
      exact congrArg some eq.symm
    · simp only [List.length_cons,Nat.add_sub_cancel,comparisonLeafOffsets,List.zipWith_cons_cons,
        ↓reduceIte,List.headD_cons,List.drop_succ_cons,List.drop_zero,List.max?_cons']
      exact congrArg some eq.symm

theorem zipWith_range_map {α β γ : Type} (n : Nat) (f : Nat → α) (g : α → β → γ)
    (offsets : List β) (default : β) (length : offsets.length = n) :
    List.zipWith g ((List.range n).map f) offsets =
      (List.range n).map (fun j => g (f j) (offsets[j]?.getD default)) := by
  apply List.ext_getElem
  · simp only [List.length_zipWith,List.length_map,List.length_range,length,min_self]
  · intro j jl jr
    have fit : j < offsets.length := List.lt_length_right_of_zipWith jl
    simp only [List.getElem_zipWith,List.getElem_map,List.getElem_range,List.getElem?_eq_getElem fit,Option.getD_some]

theorem list_extremum_finite {α : Type} [Fintype α] [Nonempty α]
    (largest : Bool) (ids : List α) (complete : ∀ a : α, a ∈ ids) (f : α → Rat) :
    (if largest then (ids.map f).max? else (ids.map f).min?) =
      some (if largest then Finset.univ.sup' Finset.univ_nonempty f
        else Finset.univ.inf' Finset.univ_nonempty f) := by
  cases largest
  · simp only [Bool.false_eq_true,↓reduceIte]
    apply List.min?_eq_some_iff.mpr
    obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset α)) Finset.univ_nonempty f
    exact ⟨List.mem_map.mpr ⟨a,complete a,eq.symm⟩,fun b member => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
      exact Finset.inf'_le _ (Finset.mem_univ j)⟩
  · simp only [↓reduceIte]
    apply List.max?_eq_some_iff.mpr
    obtain ⟨a,_,eq⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset α)) Finset.univ_nonempty f
    exact ⟨List.mem_map.mpr ⟨a,complete a,eq.symm⟩,fun b member => by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
      exact Finset.le_sup' _ (Finset.mem_univ j)⟩

end TFNP.QuadraticKKT.Backpropagation
