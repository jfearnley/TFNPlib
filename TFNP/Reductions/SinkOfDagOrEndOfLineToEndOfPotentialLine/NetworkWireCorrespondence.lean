import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.CursorCorrespondence
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkTransition
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkRank

/-! # Relate untyped machine fields to legal vertices of the ranked graph -/

namespace TFNP.PathCompression

open Kuhn MeteredSubdivision

theorem cursorCoordinates_eq (x : Source) (v : FiniteNode x) :
    cursorCoordinates (instanceCursor x v.val) = networkFields x v := by
  rcases v with ⟨v,_⟩
  cases v <;> rfl

theorem packCursor_eq (x : Source) (v : FiniteNode x) :
    packCursor (networkData x,instanceCursor x v.val) = networkEncode x v := by
  simp only [packCursor,writeSlots_eq,cursorCoordinates_eq]
  rfl

private theorem ofFields_cursor (x : Source) (tag copy owner row col : Nat) :
    (networkOfFields x [tag,copy,owner,row,col]).map (fun v => instanceCursor x v.val) =
      if cursorValid (networkDimensions (networkData x),Cursor.mk tag copy owner row col) then
        some (Cursor.mk tag copy owner row col) else none := by
  let slots := Cursor.mk tag copy owner row col
  have zero : slots = uninitializedCursor ↔ tag = 0 ∧ copy = 0 ∧ owner = 0 ∧ row = 0 ∧ col = 0 := by
    simp only [slots,uninitializedCursor,Cursor.mk.injEq]
  unfold networkOfFields
  change _ = (if cursorValid (networkDimensions (networkData x),slots) then some slots else none)
  unfold cursorValid
  dsimp only [networkDimensions,networkData]
  simp only [slots,← zero,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
  by_cases empty : slots = uninitializedCursor
  · obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := zero.mp empty
    rfl
  · rw [ite_eq_right empty]
    have notEmpty : Cursor.mk tag copy owner row col ≠ uninitializedCursor := empty
    simp only [notEmpty,false_or]
    by_cases inside : copy < lineHoles x.2 ∧ owner < dagVertexCount x.1 ∧
        col ≤ dagLength (lineHoles x.2) (dagVertexCount x.1) ∧
        row < lineHoles x.2+(dagLength (lineHoles x.2) (dagVertexCount x.1)-col)
    · rw [dite_eq_left inside]
      simp only [inside.1,inside.2.1,inside.2.2.1,inside.2.2.2,and_true]
      by_cases forward : tag = 1
      · subst tag
        rfl
      · by_cases reverse : tag = 2
        · subst tag
          rfl
        · simp [forward,reverse]
    · rw [dite_eq_right inside]
      simp only [and_assoc,inside,and_false,Option.map_none,↓reduceIte]

theorem unpackCursor_eq (x : Source) (wires : Bits) :
    unpackCursor (networkData x,wires) = (networkDecode x wires).map (fun v => instanceCursor x v.val) := by
  let width := (networkTicks x).length
  let slots := decodeSlots width networkSlots.length wires
  have size : slots.length = 5 := by
    have count (n : Nat) (w : Bits) : (decodeSlots width n w).length = n := by
      induction n generalizing w with
      | zero => rfl
      | succ n ih => simp only [decodeSlots,List.length_cons,ih]
    exact count _ _
  obtain ⟨tag,copy,owner,row,col,fields⟩ : ∃ tag copy owner row col, slots = [tag,copy,owner,row,col] := by
    generalize slots = s at size ⊢
    rcases s with _ | ⟨tag,_ | ⟨copy,_ | ⟨owner,_ | ⟨row,_ | ⟨col,rest⟩⟩⟩⟩⟩ <;> simp_all
  unfold unpackCursor networkDecode
  dsimp only
  rw [readSlots_eq]
  change (if cursorValid (networkDimensions (networkData x),cursorFromCoordinates slots) &&
    packCursor (networkData x,cursorFromCoordinates slots) == wires then
    some (cursorFromCoordinates slots) else none) =
    ((networkOfFields x slots).filter (fun v => networkEncode x v == wires)).map (fun v => instanceCursor x v.val)
  rw [fields]
  let cursor := Cursor.mk tag copy owner row col
  change (if cursorValid (networkDimensions (networkData x),cursor) &&
    packCursor (networkData x,cursor) == wires then some cursor else none) = _
  have decoded := ofFields_cursor x tag copy owner row col
  change _ = (if cursorValid (networkDimensions (networkData x),cursor) then some cursor else none) at decoded
  cases wireCase : networkOfFields x [tag,copy,owner,row,col] with
  | none =>
    rw [wireCase] at decoded
    cases valid : cursorValid (networkDimensions (networkData x),cursor) with
    | false => rfl
    | true => rw [valid,ite_eq_left rfl] at decoded; contradiction
  | some v =>
    rw [wireCase] at decoded
    cases valid : cursorValid (networkDimensions (networkData x),cursor) with
    | false => rw [valid,ite_eq_right (by decide)] at decoded; contradiction
    | true =>
      have same : instanceCursor x v.val = cursor := by
        simpa only [valid,↓reduceIte,Option.map_some,Option.some.injEq] using decoded
      have packed : packCursor (networkData x,cursor) = networkEncode x v := same ▸ packCursor_eq x v
      rw [Bool.true_and,packed]
      cases equal : networkEncode x v == wires <;> simp [equal,Option.filter,same]

theorem unpackCursor_encode (x : Source) (v : FiniteNode x) :
    unpackCursor (networkData x,networkEncode x v) = some (instanceCursor x v.val) := by
  rw [unpackCursor_eq,networkDecode_encode,Option.map_some]

theorem cursorPotential_eq (x : Source) (ready : Ready x) (v : FiniteNode x) :
    cursorPotential (networkData x,instanceCursor x v.val) = (finiteGraph x ready).potential v := by
  rcases v with ⟨v,legal⟩
  cases v with
  | start => rfl
  | forward copy p | reverse copy p =>
    have col : p.address.column ≤ dagLength (lineHoles x.2) (dagVertexCount x.1) := legal.1
    simp only [cursorPotential,instanceCursor,dagCursor,networkData,networkDimensions,finiteGraph,
      Function.comp_apply,instanceGraph,combinedNetwork,MirroredPaths.build,MirroredPaths.rank,dagGraph,
      dagPotential,min_eq_left col,indexedDag]
    rfl

theorem finiteNext_val (x : Source) (ready : Ready x) (a : FiniteNode x) :
    (finiteNext x ready a).map Subtype.val = (instanceGraph x ready).next a.val := by
  unfold finiteNext
  split <;> rename_i chosen <;> exact chosen.symm

theorem finitePrev_val (x : Source) (ready : Ready x) (a : FiniteNode x) :
    (finitePrev x ready a).map Subtype.val = (instanceGraph x ready).prev a.val := by
  unfold finitePrev
  split <;> rename_i chosen <;> exact chosen.symm

theorem networkTransitionProgram_eq (x : Source) (ready : Ready x) (outgoing : Bool) (w : Bits) :
    networkTransitionProgram (networkData x,false,outgoing,w) =
      EncodedGraph.transition (finiteGraph x ready) (networkRepresentation x) outgoing w := by
  let g := finiteGraph x ready
  have next (v : FiniteNode x) : (if outgoing then mirroredNext (networkData x,instanceCursor x v.val)
      else mirroredPrev (networkData x,instanceCursor x v.val)) =
      (if outgoing then g.next v else g.prev v).map (fun u => instanceCursor x u.val) := by
    have forward := mirroredNext_eq x ready v.val
    have back := mirroredPrev_eq x ready v.val
    rw [← finiteNext_val x ready v,Option.map_map] at forward
    rw [← finitePrev_val x ready v,Option.map_map] at back
    cases outgoing
    · exact back
    · exact forward
  unfold networkTransitionProgram EncodedGraph.transition
  dsimp only [networkRepresentation]
  simp only [Bool.false_eq_true,↓reduceIte]
  rw [unpackCursor_eq]
  cases decoded : networkDecode x w with
  | none => rfl
  | some v =>
    simp only [Option.map_some]
    rw [next v]
    cases neighbor : (if outgoing then g.next v else g.prev v) with
    | none => rfl
    | some u => exact packCursor_eq x u

private theorem folds_reverse_unsigned (bits : Bits) (acc : Nat) :
    bits.reverse.foldl LocalOpt.unsignedStep acc = 2^bits.length * acc + decodeSlot bits := by
  induction bits with
  | nil => simp [decodeSlot]
  | cons b bs ih =>
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,ih,
      LocalOpt.unsignedStep,decodeSlot,List.length_cons,pow_succ]
    rw [show 2^bs.length * 2 * acc = 2 * (2^bs.length * acc) by ac_rfl]
    omega

theorem networkPotentialProgram_eq (x : Source) (ready : Ready x) (outgoing : Bool) (w : Bits) :
    (networkTransitionProgram (networkData x,true,outgoing,w)).foldl LocalOpt.unsignedStep 0 =
      EncodedGraph.potential (finiteGraph x ready) (networkRepresentation x) w := by
  let g := finiteGraph x ready
  let width := (networkWireAxes x).length
  let rank := ((unpackCursor (networkData x,w)).map (fun p => cursorPotential (networkData x,p))).getD 0
  change (writeSlot (networkWireAxes x,rank)).reverse.foldl LocalOpt.unsignedStep 0 =
    ((networkDecode x w).map g.potential).getD 0
  rw [writeSlot_eq,folds_reverse_unsigned,Nat.mul_zero,Nat.zero_add]
  unfold rank
  rw [unpackCursor_eq]
  cases h : networkDecode x w with
  | none =>
    exact decodeSlot_encodeSlot width 0 (Nat.two_pow_pos _)
  | some v =>
    simp only [Option.map_some,Option.getD_some,cursorPotential_eq x ready v]
    exact decodeSlot_encodeSlot width (g.potential v) (networkPotential_fits x ready v)

theorem networkTransitionProgram_length (x : Source) (ready : Ready x) (potential outgoing : Bool) (w : Bits)
    (size : w.length = (networkWireAxes x).length) :
    (networkTransitionProgram (networkData x,potential,outgoing,w)).length = (networkWireAxes x).length := by
  cases potential
  · rw [networkTransitionProgram_eq x ready outgoing w]
    exact EncodedGraph.transition_width (finiteGraph x ready) (networkRepresentation x) outgoing w size
  · change ((writeSlot (networkWireAxes x,_)).reverse).length = _
    simp only [List.length_reverse,writeSlot_eq,encodeSlot_length]

theorem networkEncode_root (x : Source) :
    networkEncode x (finiteRoot x) = List.replicate (networkWireAxes x).length false := by
  change encodeSlots (networkTicks x).length (List.replicate 5 0) = _
  rw [encodeSlots_zero,networkWireAxes_length]

end TFNP.PathCompression
