import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkInstance
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkPrograms

/-! # The natural-coordinate programs implement the ranked graph -/

namespace TFNP.PathCompression

def networkData (x : Source) : NetworkData := ⟨x.1,x.2⟩

def dagCursor (tag copy : Nat) {size : Nat} (p : DagPoint size) : Cursor :=
  ⟨tag,copy,p.owner.val,p.address.row,p.address.column⟩

def instanceCursor (x : Source) : InstanceNode x → Cursor
  | .start => uninitializedCursor
  | .forward copy p => dagCursor 1 copy.val p
  | .reverse copy p => dagCursor 2 copy.val p

theorem dagCursor_seed (x : Source) (tag copy : Nat) (p : DagPoint (dagVertexCount x.1)) :
    (dagCursor tag copy p).isSeed = true ↔ p = rootPoint (indexedDagSeed x.1) := by
  rcases p with ⟨v,⟨row,col⟩⟩
  unfold Cursor.isSeed dagCursor rootPoint
  simp only [Bool.and_eq_true,beq_iff_eq,DagPoint.mk.injEq,ColumnPoint.mk.injEq,Fin.ext_iff]
  exact and_assoc

set_option maxHeartbeats 1200000 in
theorem dagNetworkNext_eq (x : Source) (valid : x.1.valid = true) (tag copy : Nat)
    (p : DagPoint (dagVertexCount x.1)) :
    dagNetworkNext (networkData x,dagCursor tag copy p) =
      (dagSuccessor (indexedDag x.1 valid) (fromLine x.2) p).map (dagCursor tag copy) := by
  let d := indexedDag x.1 valid
  let k := lineHoles x.2
  let length := dagLength k (dagVertexCount x.1)
  have chosen := dagNextNat_eq x.1 valid p.owner
  change dagNextNat (x.1,p.owner.val) = (d.next p.owner).map Fin.val at chosen
  unfold dagNetworkNext dagSuccessor
  dsimp only [networkData,networkDimensions,dagCursor]
  simp only [chosen]
  cases edge : d.next p.owner with
  | none => rfl
  | some dest =>
    simp only [Option.map_some,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
    by_cases last : p.address.column = length ∧ p.address.row < k
    · rw [ite_eq_left last,ite_eq_left last]
      rfl
    · rw [ite_eq_right last,ite_eq_right last]
      by_cases before : p.address.column < dagLength (lineHoles x.2) (dagVertexCount x.1)
      · simp only [nextColumn,ite_eq_left before]
        rw [compressionNext_eq]
        cases forward (fromLine x.2) (length-p.address.column-1) p.address.row <;> rfl
      · simp [nextColumn,before]

set_option maxHeartbeats 1200000 in
theorem dagNetworkPrev_eq (x : Source) (valid : x.1.valid = true) (tag copy : Nat)
    (p : DagPoint (dagVertexCount x.1)) :
    dagNetworkPrev (networkData x,dagCursor tag copy p) =
      (dagPredecessor (indexedDag x.1 valid) (fromLine x.2) p).map (dagCursor tag copy) := by
  let d := indexedDag x.1 valid
  let k := lineHoles x.2
  let length := dagLength k (dagVertexCount x.1)
  let candidate := p.address.row/k
  unfold dagNetworkPrev dagPredecessor
  dsimp only [networkData,networkDimensions,dagCursor]
  simp only [beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  by_cases outer : p.address.column = 0
  · simp only [ite_eq_left outer]
    change (if (candidate < dagVertexCount x.1 ∧ dagNextNat (x.1,candidate) = some p.owner.val) ∧
        0 < k then some (Cursor.mk tag copy candidate (p.address.row%k) length) else none) =
      (if fit : candidate < dagVertexCount x.1 then
        if d.next ⟨candidate,fit⟩ = some p.owner ∧ 0 < k then
          some (DagPoint.mk ⟨candidate,fit⟩ ⟨p.address.row%k,length⟩) else none
        else none).map (dagCursor tag copy)
    by_cases inside : candidate < dagVertexCount x.1
    · let owner : Fin (dagVertexCount x.1) := ⟨candidate,inside⟩
      have chosen := dagNextNat_eq x.1 valid owner
      have aligned : dagNextNat (x.1,candidate) = some p.owner.val ↔ d.next owner = some p.owner := by
        change dagNextNat (x.1,owner.val) = some p.owner.val ↔ _
        rw [chosen]
        cases d.next owner with
        | none => simp
        | some a => simp [Fin.ext_iff]
      have both : (candidate < dagVertexCount x.1 ∧ dagNextNat (x.1,candidate) = some p.owner.val) ∧ 0 < k ↔
          d.next owner = some p.owner ∧ 0 < k := by rw [aligned]; simp [inside]
      simp only [dite_eq_left inside,both]
      by_cases edge : d.next owner = some p.owner ∧ 0 < k
      · rw [ite_eq_left edge,ite_eq_left edge]
        rfl
      · rw [ite_eq_right edge,ite_eq_right edge]
        rfl
    · have impossible : ¬((candidate < dagVertexCount x.1 ∧ dagNextNat (x.1,candidate) = some p.owner.val) ∧ 0 < k) :=
        fun h => inside h.1.1
      simp only [dite_eq_right inside,ite_eq_right impossible,Option.map_none]
  · simp only [ite_eq_right outer]
    have next := dagNextNat_eq x.1 valid p.owner
    rw [next]
    cases selected : d.next p.owner with
    | none => rfl
    | some target =>
      simp only [Option.map_some,Option.isSome_some,true_and,↓reduceIte]
      by_cases within : p.address.column ≤ dagLength (lineHoles x.2) (dagVertexCount x.1)
      · rw [ite_eq_left within,prevColumn,ite_eq_left ⟨Nat.pos_of_ne_zero outer,within⟩]
        rw [compressionPrev_eq]
        cases backward (fromLine x.2) (length-p.address.column) p.address.row <;> rfl
      · have invalid : ¬(0 < p.address.column ∧ p.address.column ≤ dagLength (lineHoles x.2) (dagVertexCount x.1)) := fun h => within h.2
        simp only [ite_eq_right within,prevColumn,ite_eq_right invalid,Option.map_none]

private theorem dagCursor_root (x : Source) (tag copy : Nat) :
    dagCursor tag copy (rootPoint (indexedDagSeed x.1)) = seedCursor tag copy := rfl

set_option maxHeartbeats 1000000 in
theorem mirroredNext_eq (x : Source) (ready : Ready x) (p : InstanceNode x) :
    mirroredNext (networkData x,instanceCursor x p) = ((instanceGraph x ready).next p).map (instanceCursor x) := by
  let d := indexedDag x.1 ready.dagValid
  let m := fromLine x.2
  let root := rootPoint (indexedDagSeed x.1)
  cases p with
  | start =>
    change (matchNextNat (x.2,lineHoles x.2)).map (seedCursor 1) =
      ((m.next (Fin.last (lineHoles x.2))).map (fun copy => MirroredPaths.Node.forward copy root)).map (instanceCursor x)
    rw [show matchNextNat (x.2,lineHoles x.2) = _ from matchNextNat_eq x.2 (Fin.last (lineHoles x.2))]
    simp only [Option.map_map,Function.comp_def,instanceCursor,root,dagCursor_root]
    rfl
  | forward copy p =>
    change dagNetworkNext (networkData x,dagCursor 1 copy.val p) =
      ((dagSuccessor d m p).map (MirroredPaths.Node.forward copy)).map (instanceCursor x)
    rw [dagNetworkNext_eq x ready.dagValid,Option.map_map]
    rfl
  | reverse copy p =>
    have previous := dagNetworkPrev_eq x ready.dagValid 2 copy.val p
    have next := dagNetworkNext_eq x ready.dagValid 2 copy.val p
    change _ = (dagPredecessor d m p).map (dagCursor 2 copy.val) at previous
    change _ = (dagSuccessor d m p).map (dagCursor 2 copy.val) at next
    change (match dagNetworkPrev (networkData x,dagCursor 2 copy.val p) with
      | some old => some old
      | none => if (dagNetworkNext (networkData x,dagCursor 2 copy.val p)).isSome then
          if (dagCursor 2 copy.val p).isSeed then (matchNextNat (x.2,copy.val)).map (seedCursor 1)
          else some (dagCursor 1 copy.val p)
        else none) = ((MirroredPaths.successor (dagGraph d m) m root (.reverse copy p)).map (instanceCursor x))
    rw [previous,next,MirroredPaths.successor]
    dsimp only [dagGraph]
    cases h : dagPredecessor d m p with
    | some old => rfl
    | none =>
      simp only [Option.map_none,Option.isSome_map,dagCursor_seed]
      by_cases active : (dagSuccessor d m p).isSome = true
      · erw [ite_eq_left active,ite_eq_left active]
        by_cases first : p = root
        · rw [ite_eq_left first,ite_eq_left first,
            show matchNextNat (x.2,copy.val) = (m.next copy.castSucc).map Fin.val from matchNextNat_eq x.2 copy.castSucc]
          simp only [Option.map_map,Function.comp_def,instanceCursor,root,dagCursor_root]
        · rw [ite_eq_right first,ite_eq_right first]
          rfl
      · erw [ite_eq_right active,ite_eq_right active]
        rfl

set_option maxHeartbeats 1000000 in
theorem mirroredPrev_eq (x : Source) (ready : Ready x) (p : InstanceNode x) :
    mirroredPrev (networkData x,instanceCursor x p) = ((instanceGraph x ready).prev p).map (instanceCursor x) := by
  let d := indexedDag x.1 ready.dagValid
  let m := fromLine x.2
  let root := rootPoint (indexedDagSeed x.1)
  cases p with
  | start => rfl
  | reverse copy p =>
    change dagNetworkNext (networkData x,dagCursor 2 copy.val p) =
      ((dagSuccessor d m p).map (MirroredPaths.Node.reverse copy)).map (instanceCursor x)
    rw [dagNetworkNext_eq x ready.dagValid,Option.map_map]
    rfl
  | forward copy p =>
    have previous := dagNetworkPrev_eq x ready.dagValid 1 copy.val p
    have next := dagNetworkNext_eq x ready.dagValid 1 copy.val p
    change _ = (dagPredecessor d m p).map (dagCursor 1 copy.val) at previous
    change _ = (dagSuccessor d m p).map (dagCursor 1 copy.val) at next
    change (match dagNetworkPrev (networkData x,dagCursor 1 copy.val p) with
      | some old => some old
      | none => if (dagNetworkNext (networkData x,dagCursor 1 copy.val p)).isSome then
          if (dagCursor 1 copy.val p).isSeed then (matchPrevNat (x.2,copy.val)).map (fun k =>
            if k < lineHoles x.2 then seedCursor 2 k else uninitializedCursor)
          else some (dagCursor 2 copy.val p)
        else none) = ((MirroredPaths.predecessor (dagGraph d m) m root (.forward copy p)).map (instanceCursor x))
    rw [previous,next,MirroredPaths.predecessor]
    dsimp only [dagGraph]
    cases h : dagPredecessor d m p with
    | some old => rfl
    | none =>
      simp only [Option.map_none,Option.isSome_map,dagCursor_seed]
      by_cases active : (dagSuccessor d m p).isSome = true
      · erw [ite_eq_left active,ite_eq_left active]
        by_cases first : p = root
        · rw [ite_eq_left first,ite_eq_left first,
            show matchPrevNat (x.2,copy.val) = (m.prev copy).map Fin.val from matchPrevNat_eq x.2 copy]
          cases h : m.prev copy with
          | none => rfl
          | some source =>
            simp only [Option.map_some,Option.some.injEq]
            by_cases inside : source.val < lineHoles x.2
            · simp only [ite_eq_left inside,dite_eq_left inside,instanceCursor,root,dagCursor_root]
            · simp only [ite_eq_right inside,dite_eq_right inside,instanceCursor]
        · rw [ite_eq_right first,ite_eq_right first]
          rfl
      · erw [ite_eq_right active,ite_eq_right active]
        rfl

end TFNP.PathCompression
