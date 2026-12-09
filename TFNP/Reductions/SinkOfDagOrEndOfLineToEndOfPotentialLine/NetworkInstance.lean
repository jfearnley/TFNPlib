import TFNP.Problems.SinkOfDagOrEndOfLine
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.CombinedNetwork
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.IndexedDag
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.LineMatching

/-! # Connect the ranked network to the two concrete verifier relations -/

namespace TFNP.PathCompression

open MeteredSubdivision

abbrev Source := SinkOfDag.Instance × EndOfLine.Instance
abbrev Answer := Sum SinkOfDag.Answer EndOfLine.Answer

def IsSolution (x : Source) : Answer → Prop
  | .inl a => SinkOfDag.IsSolution x.1 a
  | .inr a => EndOfLine.IsSolution x.2 a

theorem lineWidth_positive (x : EndOfLine.Instance) (valid : x.valid = true) : 0 < x.successor.inputWidth := by
  by_contra no
  have zero := Nat.eq_zero_of_not_pos no
  have h := valid
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true',beq_eq_false_iff_ne] at h
  have size : (x.successor.eval x.zero).length = 0 :=
    (x.successor.eval_length _).trans (h.1.1.1.1.2.symm.trans zero)
  have atStart : x.zero.length = 0 := x.successor.zero_length.trans zero
  exact h.2 ((List.length_eq_zero_iff.mp size).trans (List.length_eq_zero_iff.mp atStart).symm)

theorem lineHoles_positive (x : EndOfLine.Instance) (valid : x.valid = true) : 0 < lineHoles x := by
  have count := lineHoles_succ x
  have width := lineWidth_positive x valid
  have many : 2 ≤ PlanarPath.vertexCount x := by
    rw [PlanarPath.vertexCount_eq x]
    exact (by decide : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) width)
  omega

structure Ready (x : Source) where
  dagValid : x.1.valid = true
  lineValid : x.2.valid = true
  dagReady : ((dagGraph (indexedDag x.1 dagValid) (fromLine x.2)).next (rootPoint (indexedDagSeed x.1))).isSome = true
  bridgeReady : (lineNext x.2 (Fin.last (lineHoles x.2))).isSome = true

abbrev InstanceNode (x : Source) := NetworkNode (lineHoles x.2) (dagVertexCount x.1)

def instanceGraph (x : Source) (ready : Ready x) : PotentialGraph (InstanceNode x) :=
  combinedNetwork (indexedDag x.1 ready.dagValid) (fromLine x.2) (indexedDagSeed x.1) rfl ready.dagReady
    (indexedDagCap x.1) (indexedDag_bounded x.1 ready.dagValid)

theorem instanceGraph_ready (x : Source) (ready : Ready x) :
    let graph := instanceGraph x ready
    graph.prev .start = none ∧ (graph.next .start).isSome = true ∧ graph.potential .start = 0 :=
  combinedNetwork_start (indexedDag x.1 ready.dagValid) (fromLine x.2) (indexedDagSeed x.1)
    rfl ready.dagReady (indexedDagCap x.1) (indexedDag_bounded x.1 ready.dagValid) ready.bridgeReady

set_option maxHeartbeats 1500000 in
theorem ready_or_answer (x : Source) : Nonempty (Ready x) ∨ ∃ a : Answer, IsSolution x a := by
  cases dv : x.1.valid with
  | false => exact Or.inr ⟨.inl .invalidInstance,by change !x.1.valid = true; rw [dv]; rfl⟩
  | true =>
    cases lv : x.2.valid with
    | false => exact Or.inr ⟨.inr .invalidInstance,by change !x.2.valid = true; rw [lv]; rfl⟩
    | true =>
      cases bridge : lineNext x.2 (Fin.last (lineHoles x.2)) with
      | none =>
        have accepted := missingLineNext x.2 lv (Fin.last (lineHoles x.2)) bridge
        exact Or.inr ⟨.inr (.vertex (PlanarPath.bitsAt x.2 (lineHoles x.2))),accepted⟩
      | some j =>
        let d := indexedDag x.1 dv
        let m := fromLine x.2
        let seed := indexedDagSeed x.1
        cases root : (dagGraph d m).next (rootPoint seed) with
        | none =>
          rcases blockedRoot_recovers d m seed (lineHoles_positive x.2 lv) root with stopped | missing
          · exact Or.inr ⟨.inl .stoppedStart,stoppedIndexedDag x.1 dv stopped⟩
          · obtain ⟨i,unmatched⟩ := missing
            exact Or.inr ⟨.inr (.vertex (PlanarPath.bitsAt x.2 i.val)),missingLineNext x.2 lv i unmatched⟩
        | some q =>
          have dagReady : ((dagGraph d m).next (rootPoint seed)).isSome = true := by rw [root]; rfl
          exact Or.inl ⟨⟨dv,lv,dagReady,by rw [bridge]; rfl⟩⟩

theorem instanceGraph_endpoint (x : Source) (ready : Ready x) (v : InstanceNode x) (other : v ≠ .start)
    (endpoint : ((instanceGraph x ready).next v).isSome ≠ ((instanceGraph x ready).prev v).isSome) :
    ∃ a : Answer, IsSolution x a := by
  rcases combinedNetwork_endpoint (indexedDag x.1 ready.dagValid) (fromLine x.2) (indexedDagSeed x.1)
    rfl ready.dagReady (indexedDagCap x.1) (indexedDag_bounded x.1 ready.dagValid) v other endpoint with
    sink | failedForward | failedBackward
  · obtain ⟨p,q,edge,stopped⟩ := sink
    exact ⟨.inl (.beforeSink (dagBitsAt x.1 p.val)),indexedDagSink x.1 ready.dagValid p q edge stopped⟩
  · obtain ⟨i,missing⟩ := failedForward
    exact ⟨.inr (.vertex (PlanarPath.bitsAt x.2 i.val)),missingLineNext x.2 ready.lineValid i missing⟩
  · obtain ⟨j,missing⟩ := failedBackward
    exact ⟨.inr (.vertex (PlanarPath.bitsAt x.2 (j.val+1))),missingLinePrev x.2 ready.lineValid j missing⟩

end TFNP.PathCompression
