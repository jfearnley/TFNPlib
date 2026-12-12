import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Pairing

/-! # The payoffs of a group use only the two adjacent links -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar

open Polymatrix

private theorem sum_at {l : List Nat} (nodup : l.Nodup) (i : Nat) (f : Nat → Rat) :
    (l.map fun k => if i = k then f k else 0).sum = if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp
  | cons k rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    simp only [List.map_cons, List.sum_cons, ih unique, List.mem_cons]
    by_cases eq : i = k
    · subst i
      simp [absent]
    · simp [eq]

theorem spineScore_adjacent (links : Data) (p : Profile) (i : Nat) (a : Action)
    (inside : i ≤ links.length) :
    spineScore links p i a =
      (if i < links.length then expected (links[i]?.getD default).spine.left a (spine p (i+1)) else 0) +
      if 0 < i then
        expected (links[i-1]?.getD default).spine.right a (spine p (i-1)) +
        expected (links[i-1]?.getD default).branch.right a (leaf p (i-1))
      else 0 := by
  let outgoing (k : Nat) := expected (links[k]?.getD default).spine.left a (spine p (k+1))
  let incoming (k : Nat) := expected (links[k]?.getD default).spine.right a (spine p k) +
    expected (links[k]?.getD default).branch.right a (leaf p k)
  have split :
      ((List.range links.length).map fun edge =>
        (if i = edge then outgoing edge else 0) + if i = edge + 1 then incoming edge else 0).sum =
        spineScore links p i a := by
    unfold spineScore spineContribution
    apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    by_cases first : i = k
    · simp [outgoing, first]
    · simp [first, incoming]
  rw [← split, List.sum_map_add, sum_at List.nodup_range]
  simp only [List.mem_range]
  by_cases pos : 0 < i
  · have eq (k : Nat) : (i = k+1) = (i-1 = k) := propext (by omega)
    simp_rw [eq]
    rw [sum_at List.nodup_range]
    simp only [List.mem_range, ite_eq_left (by omega : i-1 < links.length), ite_eq_left pos, outgoing, incoming]
  · have eq (k : Nat) : i ≠ k+1 := by omega
    simp [eq, pos, outgoing]

theorem leafScore_adjacent (links : Data) (p : Profile) (i : Nat) (a : Action) :
    leafScore links p i a =
      if i < links.length then expected (links[i]?.getD default).branch.left a (spine p (i+1)) else 0 := by
  unfold leafScore leafContribution
  rw [sum_at List.nodup_range]
  simp only [List.mem_range]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
