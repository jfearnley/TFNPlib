import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnGridKey
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnWeights
import PTime.Compile

/-!
# Grid vertices on natural-coordinate lists

Compute a Kuhn vertex from ordinary lists by finding each coordinate's
step. Adjacent differences give the nonnegative weights used by the
displacement coloring.
-/

namespace TFNP.Kuhn

def keyVertex (input : List Nat × List Nat × Nat) : List Nat :=
  let (corner, order, k) := input
  corner.zipIdx.map (fun (x,j) => x + if order.idxOf j < k then 1 else 0)

def keyVertexWeights (input : List Nat × List Nat × Nat) : List Nat :=
  let vertex := keyVertex input
  List.zipWith Nat.sub vertex (0 :: vertex)

theorem keyVertex_length (corner order : List Nat) (k : Nat) :
    (keyVertex (corner,order,k)).length = corner.length := by
  simp only [keyVertex, List.length_map, List.length_zipIdx]

theorem keyVertexWeights_length (corner order : List Nat) (k : Nat) :
    (keyVertexWeights (corner,order,k)).length = corner.length := by
  simp only [keyVertexWeights, List.length_zipWith, List.length_cons, keyVertex_length, Nat.min_eq_left (Nat.le_succ _)]

private theorem GridCell.key_stepIndex {height : Nat} {side : Int} (cell : GridCell height side)
    (i : Fin cell.dimension) :
    cell.key.order.idxOf i.val = (cell.simplex.order.symm i).val := by
  let j := cell.simplex.order.symm i
  have inside : j.val < cell.key.order.length := by simp [GridCell.key,j]
  have nodup : cell.key.order.Nodup := by
    apply List.nodup_ofFn.mpr
    exact fun _ _ h => cell.simplex.order.injective (Fin.ext h)
  have value : cell.key.order[j.val] = i.val := by
    change (List.ofFn fun t => (cell.simplex.order t).val)[j.val]'(by simp) = _
    rw [List.getElem_ofFn]
    exact congrArg Fin.val (cell.simplex.order.apply_symm_apply i)
  simpa only [value] using nodup.idxOf_getElem j.val inside

theorem GridCell.keyVertex_correct {height : Nat} {side : Int} (cell : GridCell height side)
    (k : Fin (cell.dimension+1)) :
    keyVertex (cell.key.origin,cell.key.order,k.val) =
      List.ofFn (fun i => (cell.simplex.vertex k i).toNat) := by
  apply List.ext_getElem
  · simp only [keyVertex_length, GridCell.key, List.length_ofFn]
  · intro j h1 h2
    have inside : j < cell.dimension := by simpa only [List.length_ofFn] using h2
    let i : Fin cell.dimension := ⟨j,inside⟩
    have index := cell.key_stepIndex i
    simp only [keyVertex, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn,
      GridCell.key]
    change (cell.simplex.origin i).toNat + (if cell.key.order.idxOf i.val < k.val then 1 else 0) =
      (cell.simplex.vertex k i).toNat
    rw [index]
    have nonnegative := cell.domain.lower i
    unfold Simplex.vertex
    split <;> omega

theorem GridCell.keyVertexWeights_correct {height : Nat} {side : Int} (cell : GridCell height side)
    (k : Fin (cell.dimension+1)) :
    keyVertexWeights (cell.key.origin,cell.key.order,k.val) =
      List.ofFn (fun i => (weight (cell.simplex.vertex k) i).toNat) := by
  let point := cell.simplex.vertex k
  have domain := (cell.simplex.inChamber_iff side).mp cell.domain k
  simp only [keyVertexWeights, cell.keyVertex_correct]
  apply List.ext_getElem
  · simp [List.length_zipWith]
  · intro j hj hk
    have bound : j < cell.dimension := by simpa only [List.length_ofFn] using hk
    rw [List.getElem_zipWith, List.getElem_ofFn, List.getElem_ofFn]
    cases j with
    | zero =>
      have prefixValue := prefixCoordinate_succ point bound
      change (point ⟨0,bound⟩).toNat - 0 = _
      unfold weight
      rw [prefixValue, prefixCoordinate_zero, sub_zero, Nat.sub_zero]
    | succ j =>
      have prev : j < cell.dimension := by omega
      rw [List.getElem_cons_succ, List.getElem_ofFn]
      have sorted := domain.sorted (show (⟨j,prev⟩ : Fin cell.dimension) ≤ ⟨j+1,bound⟩ from Nat.le_succ _)
      have prevPositive := domain.lower ⟨j,prev⟩
      have nextPositive := domain.lower ⟨j+1,bound⟩
      change point ⟨j,prev⟩ ≤ point ⟨j+1,bound⟩ at sorted
      change 0 ≤ point ⟨j,prev⟩ at prevPositive
      change 0 ≤ point ⟨j+1,bound⟩ at nextPositive
      unfold weight
      rw [prefixCoordinate_succ _ bound, prefixCoordinate_succ _ prev]
      change (point ⟨j+1,bound⟩).toNat - (point ⟨j,prev⟩).toNat =
        (point ⟨j+1,bound⟩ - point ⟨j,prev⟩).toNat
      omega

ptime_compile keyVertex
ptime_compile keyVertexWeights

end TFNP.Kuhn
