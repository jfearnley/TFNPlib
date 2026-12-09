import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.FiniteNetwork
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkWireCorrespondence

/-! # Check the start and select the witness at a reported network endpoint -/

namespace TFNP.PathCompression

open PlanarPath

def preliminaryAnswer (data : NetworkData) : Option Answer :=
  let dag := data.dag
  let line := data.line
  let last := lineHoles line
  if !dag.valid then some (.inl .invalidInstance)
  else if !line.valid then some (.inr .invalidInstance)
  else if !dag.hasEdge dag.start then some (.inl .stoppedStart)
  else if (matchNextNat (line,last)).isNone then some (.inr (.vertex (bitsAt line last)))
  else if (matchNextNat (line,0)).isNone then some (.inr (.vertex line.zero))
  else none

def cursorAnswer : NetworkData × Cursor → Answer
  | (data,p) =>
    match dagNetworkPrev (data,p) with
    | some previous =>
      if (dagNextNat (data.dag,p.owner)).isNone then .inl (.beforeSink (dagBitsAt data.dag previous.owner))
      else .inr (.vertex (bitsAt data.line p.row))
    | none =>
      if p.tag == 2 then .inr (.vertex (bitsAt data.line p.copy))
      else .inr (.vertex (bitsAt data.line (p.copy+1)))

def recoverNetworkAnswer (input : NetworkData × EndOfPotentialLine.Answer) : Answer :=
  let (data,answer) := input
  match preliminaryAnswer data with
  | some early => early
  | none =>
    match answer with
    | .line wires => (unpackCursor (data,wires)).elim (.inl .stoppedStart) (fun p => cursorAnswer (data,p))
    | _ => .inl .stoppedStart

theorem preliminaryAnswer_correct (data : NetworkData) (answer : Answer)
    (returned : preliminaryAnswer data = some answer) : IsSolution (sourcePair data) answer := by
  unfold preliminaryAnswer at returned
  dsimp only at returned
  by_cases dagValid : data.dag.valid = true
  · by_cases lineValid : data.line.valid = true
    · by_cases actualStart : data.dag.hasEdge data.dag.start = true
      · let last := Fin.last (lineHoles data.line)
        have first := matchNextNat_eq data.line last
        cases lastPort : lineNext data.line last with
        | none =>
          have test : matchNextNat (data.line,lineHoles data.line) = none := first.trans (by rw [lastPort]; rfl)
          obtain rfl := Option.some.inj (by simpa [dagValid,lineValid,actualStart,test] using returned)
          exact missingLineNext data.line lineValid last lastPort
        | some k =>
          have test : matchNextNat (data.line,lineHoles data.line) = some k.val := first.trans (by rw [lastPort]; rfl)
          let zero : Fin (lineHoles data.line+1) := ⟨0,Nat.succ_pos _⟩
          have second := matchNextNat_eq data.line zero
          cases zeroPort : lineNext data.line zero with
          | none =>
            have testZero : matchNextNat (data.line,0) = none := second.trans (by rw [zeroPort]; rfl)
            obtain rfl := Option.some.inj (by simpa [dagValid,lineValid,actualStart,test,testZero] using returned)
            have accepted := missingLineNext data.line lineValid zero zeroPort
            change EndOfLine.IsSolution data.line (.vertex (bitsAt data.line 0)) at accepted
            rw [bitsAt_zero] at accepted
            exact accepted
          | some j =>
            have testZero : matchNextNat (data.line,0) = some j.val := second.trans (by rw [zeroPort]; rfl)
            simp [dagValid,lineValid,actualStart,test,testZero] at returned
      · obtain rfl := Option.some.inj (by simpa [dagValid,lineValid,actualStart] using returned)
        change (data.dag.valid && !(data.dag.hasEdge data.dag.start)) = true
        simp [dagValid,actualStart]
    · obtain rfl := Option.some.inj (by simpa [dagValid,lineValid] using returned)
      change !data.line.valid = true
      simp [lineValid]
  · obtain rfl := Option.some.inj (by simpa [dagValid] using returned)
    change !data.dag.valid = true
    simp [dagValid]

set_option maxHeartbeats 1500000 in
theorem preliminaryAnswer_ready (data : NetworkData) (passed : preliminaryAnswer data = none) :
    Nonempty (Ready (sourcePair data)) := by
  have dagValid : data.dag.valid = true := by
    cases valid : data.dag.valid
    · simp [preliminaryAnswer,valid] at passed
    · rfl
  have lineValid : data.line.valid = true := by
    cases valid : data.line.valid
    · simp [preliminaryAnswer,dagValid,valid] at passed
    · rfl
  have actualStart : data.dag.hasEdge data.dag.start = true := by
    cases active : data.dag.hasEdge data.dag.start
    · simp [preliminaryAnswer,dagValid,lineValid,active] at passed
    · rfl
  let last := Fin.last (lineHoles data.line)
  have bridge : (lineNext data.line last).isSome = true := by
    cases check : lineNext data.line last with
    | none =>
      have test : matchNextNat (data.line,lineHoles data.line) = none :=
        (matchNextNat_eq data.line last).trans (by rw [check]; rfl)
      simp [preliminaryAnswer,dagValid,lineValid,actualStart,test] at passed
    | some copy => rfl
  let zero : Fin (lineHoles data.line+1) := ⟨0,Nat.succ_pos _⟩
  have first : (lineNext data.line zero).isSome = true := by
    cases l : lineNext data.line last with
    | none => simp [l] at bridge
    | some j =>
      have test : matchNextNat (data.line,lineHoles data.line) = some j.val :=
        (matchNextNat_eq data.line last).trans (by rw [l]; rfl)
      cases check : lineNext data.line zero with
      | none =>
        have testZero : matchNextNat (data.line,0) = none :=
          (matchNextNat_eq data.line zero).trans (by rw [check]; rfl)
        simp [preliminaryAnswer,dagValid,lineValid,actualStart,test,testZero] at passed
      | some copy => rfl
  refine ⟨⟨dagValid,lineValid,?_,bridge⟩⟩
  let seed := indexedDagSeed data.dag
  let d := indexedDag data.dag dagValid
  let m := fromLine data.line
  have active : (d.next seed).isSome = true := by
    change (indexedDagNext data.dag dagValid seed).isSome = true
    simp [indexedDagNext,show dagBitsAt data.dag seed.val = data.dag.start from dagBitsAt_zero data.dag,actualStart]
  change (dagSuccessor d m (rootPoint seed)).isSome = true
  cases step : d.next seed with
  | none => simp [step] at active
  | some next =>
    let length := dagLength (lineHoles data.line) (dagVertexCount data.dag)
    have positive := lineHoles_positive data.line lineValid
    by_cases lengthZero : length = 0
    · simp [dagSuccessor,step,rootPoint,lengthZero,positive,length]
    · have nonzero := Nat.pos_of_ne_zero lengthZero
      cases firstPort : lineNext data.line zero with
      | none => simp [firstPort] at first
      | some hole =>
        have scheduled := (show m.next 0 = some hole from firstPort)
        have notLast : 0 ≠ dagLength (lineHoles data.line) (dagVertexCount data.dag) := nonzero.ne
        simp [dagSuccessor,step,rootPoint,notLast,nextColumn,nonzero,forward,scheduled,length]

private theorem sinkCursorAnswer (x : Source) (ready : Ready x) (tag copy : Nat)
    (p : DagPoint (dagVertexCount x.1))
    (incoming : (dagPredecessor (indexedDag x.1 ready.dagValid) (fromLine x.2) p).isSome = true)
    (blocked : dagSuccessor (indexedDag x.1 ready.dagValid) (fromLine x.2) p = none) :
    IsSolution x (cursorAnswer (networkData x,dagCursor tag copy p)) := by
  let d := indexedDag x.1 ready.dagValid
  let m := fromLine x.2
  change (dagPredecessor d m p).isSome = true at incoming
  cases goesBack : dagPredecessor d m p with
  | none => simp only [goesBack,Option.isSome_none,Bool.false_eq_true] at incoming
  | some prev =>
    have arrives := dagPredecessor_successor d m prev p goesBack
    have program := dagNetworkPrev_eq x ready.dagValid tag copy p
    change _ = (dagPredecessor d m p).map (dagCursor tag copy) at program
    rw [goesBack,Option.map_some] at program
    have next := dagNextNat_eq x.1 ready.dagValid p.owner
    cases target : d.next p.owner with
    | none =>
      have done : dagNextNat (x.1,p.owner.val) = none := next.trans (by rw [target,Option.map_none])
      simp only [cursorAnswer]
      rw [program]
      simp only [networkData,dagCursor,done,Option.isNone_none,↓reduceIte]
      exact indexedDagSink x.1 ready.dagValid prev.owner p.owner
        (dagSink_edge_of_stopped d m prev p arrives target) target
    | some dest =>
      have active : dagNextNat (x.1,p.owner.val) = some dest.val := next.trans (by rw [target,Option.map_some])
      have safe := (dagSuccessor_bounds d m prev p arrives).2
      rcases forwardBlocks_recover_at_row d m p safe blocked with stopped | ⟨row,here,absent⟩
      · rw [target] at stopped
        contradiction
      · simp only [cursorAnswer]
        rw [program]
        simp only [networkData,dagCursor,active,Option.isNone_some,Bool.false_eq_true,↓reduceIte]
        rw [← here]
        exact missingLineNext x.2 ready.lineValid row absent

set_option maxHeartbeats 1200000 in
theorem cursorAnswer_correct (x : Source) (ready : Ready x) (v : InstanceNode x) (other : v ≠ .start)
    (endpoint : ((instanceGraph x ready).next v).isSome ≠ ((instanceGraph x ready).prev v).isSome) :
    IsSolution x (cursorAnswer (networkData x,instanceCursor x v)) := by
  let d := indexedDag x.1 ready.dagValid
  let m := fromLine x.2
  have cause := MirroredPaths.endpoint_at_copy (dagGraph d m) m (rootPoint (indexedDagSeed x.1)) v other endpoint
  cases v with
  | start => exact (other rfl).elim
  | forward copy p =>
    rcases cause with ⟨incoming,blocked⟩ | ⟨noBefore,missing⟩
    · exact sinkCursorAnswer x ready 1 copy.val p incoming blocked
    · have previous := dagNetworkPrev_eq x ready.dagValid 1 copy.val p
      change _ = (dagPredecessor d m p).map (dagCursor 1 copy.val) at previous
      change dagPredecessor d m p = none at noBefore
      rw [noBefore,Option.map_none] at previous
      change IsSolution x (cursorAnswer (networkData x,dagCursor 1 copy.val p))
      simp only [cursorAnswer]
      rw [previous]
      exact missingLinePrev x.2 ready.lineValid copy missing
  | reverse copy p =>
    rcases cause with ⟨incoming,blocked⟩ | ⟨noBefore,missing⟩
    · exact sinkCursorAnswer x ready 2 copy.val p incoming blocked
    · have previous := dagNetworkPrev_eq x ready.dagValid 2 copy.val p
      change _ = (dagPredecessor d m p).map (dagCursor 2 copy.val) at previous
      change dagPredecessor d m p = none at noBefore
      rw [noBefore,Option.map_none] at previous
      change IsSolution x (cursorAnswer (networkData x,dagCursor 2 copy.val p))
      simp only [cursorAnswer]
      rw [previous]
      exact missingLineNext x.2 ready.lineValid copy.castSucc missing

theorem recoverNetworkAnswer_correct (x : Source) (ready : Ready x)
    (y : EndOfPotentialLine.Instance) (valid : y.valid = true)
    (width : y.line.successor.inputWidth = (networkWireAxes x).length)
    (origin : y.line.zero = networkEncode x (finiteRoot x))
    (next : ∀ w, w.length = (networkWireAxes x).length → y.line.successor.eval w =
      EncodedGraph.transition (finiteGraph x ready) (networkRepresentation x) true w)
    (prev : ∀ w, w.length = (networkWireAxes x).length → y.line.predecessor.eval w =
      EncodedGraph.transition (finiteGraph x ready) (networkRepresentation x) false w)
    (rank : ∀ w, w.length = (networkWireAxes x).length → y.value w =
      EncodedGraph.potential (finiteGraph x ready) (networkRepresentation x) w)
    (answer : EndOfPotentialLine.Answer) (accepted : EndOfPotentialLine.IsSolution y answer) :
    IsSolution x (recoverNetworkAnswer (networkData x,answer)) := by
  cases early : preliminaryAnswer (networkData x) with
  | some a =>
    have checked := preliminaryAnswer_correct (networkData x) a early
    change IsSolution x a at checked
    simpa only [recoverNetworkAnswer,early] using checked
  | none =>
    obtain ⟨before,after,_⟩ := finiteGraph_start x ready
    obtain ⟨w,v,rfl,wires,other,degree⟩ := EncodedGraph.lineEndpoint (finiteGraph x ready)
      (networkRepresentation x) (finiteRoot x) ⟨before,after⟩ y valid width origin
      next prev rank answer accepted
    change w = networkEncode x v at wires
    subst w
    have different : v.val ≠ .start := fun eq => other (Subtype.ext eq)
    have endpoint : ((instanceGraph x ready).next v.val).isSome ≠ ((instanceGraph x ready).prev v.val).isSome := by
      rw [← finiteNext_val x ready v,← finitePrev_val x ready v,Option.isSome_map,Option.isSome_map]
      exact degree
    simpa only [recoverNetworkAnswer,early,unpackCursor_encode,Option.elim_some] using
      cursorAnswer_correct x ready v.val different endpoint

end TFNP.PathCompression
