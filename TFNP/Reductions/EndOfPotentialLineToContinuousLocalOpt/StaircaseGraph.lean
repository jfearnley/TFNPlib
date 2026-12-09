import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseAddress
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueries

/-! # Restrict the metered graph to the vertices encoded by the grid -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine

abbrev MeteredVertex (x : EndOfPotentialLine.Instance) :=
  {v : Vertex Bits // (vertexWires v).length = x.line.successor.inputWidth}

private theorem increasingWidths (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Bits)
    (edge : (increasingGraph x).next a = some b) :
    a.length = x.line.successor.inputWidth ∧ b.length = x.line.successor.inputWidth := by
  have line := x.valid_line valid
  simp only [EndOfLine.Instance.valid,BooleanCircuit.validSelfMap,Bool.and_eq_true,beq_iff_eq] at line
  obtain ⟨forward,back,_,_⟩ := (increasingNext_iff x a b).mp edge
  refine ⟨?_,?_⟩
  · rw [← back,BooleanCircuit.eval_length]
    exact line.1.1.1.2.2.symm.trans line.1.1.2.symm
  · rw [← forward,BooleanCircuit.eval_length]
    exact line.1.1.1.1.2.symm

theorem meteredGraph_widths (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Vertex Bits)
    (edge : (meteredGraph x).next a = some b) :
    (vertexWires a).length = x.line.successor.inputWidth ∧ (vertexWires b).length = x.line.successor.inputWidth := by
  let g := increasingGraph x
  change directionNext g a = some b at edge
  cases a with
  | original tail =>
    cases chosen : g.next tail with
    | none => simp only [directionNext,chosen,Option.map_none,reduceCtorEq] at edge
    | some head =>
      have width := increasingWidths x valid tail head chosen
      simp only [directionNext,chosen,Option.map_some,Option.some.injEq] at edge
      subst b
      split
      · exact width
      · exact ⟨width.1,width.1⟩
  | between tail tick =>
    cases chosen : g.next tail with
    | none => simp only [directionNext,chosen,Option.bind_none,reduceCtorEq] at edge
    | some head =>
      have width := increasingWidths x valid tail head chosen
      simp only [directionNext,chosen,Option.bind_some] at edge
      split at edge
      · have eq := Option.some.inj edge
        subst b
        split
        · exact width
        · exact ⟨width.1,width.1⟩
      · contradiction

private def meteredNext (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : MeteredVertex x) : Option (MeteredVertex x) :=
  match edge : (meteredGraph x).next a.val with
  | none => none
  | some b => some ⟨b,(meteredGraph_widths x valid a.val b edge).2⟩

private def meteredPrev (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (b : MeteredVertex x) : Option (MeteredVertex x) :=
  match edge : (meteredGraph x).prev b.val with
  | none => none
  | some a => some ⟨a,(meteredGraph_widths x valid a b.val (((meteredGraph x).inv a b.val).mpr edge)).1⟩

private theorem meteredNext_val (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : MeteredVertex x) :
    (meteredNext x valid a).map Subtype.val = (meteredGraph x).next a.val := by
  unfold meteredNext
  split <;> rename_i chosen <;> exact chosen.symm

private theorem meteredPrev_val (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (b : MeteredVertex x) :
    (meteredPrev x valid b).map Subtype.val = (meteredGraph x).prev b.val := by
  unfold meteredPrev
  split <;> rename_i chosen <;> exact chosen.symm

private theorem projected_some {α : Type} {P : α → Prop} (chosen : Option {a // P a}) (v : {a // P a}) :
    chosen = some v ↔ chosen.map Subtype.val = some v.val := by
  cases chosen
  · simp
  · simp [Subtype.ext_iff]

def meteredWireGraph (x : EndOfPotentialLine.Instance) (valid : x.valid = true) : PotentialGraph (MeteredVertex x) where
  next := meteredNext x valid
  prev := meteredPrev x valid
  potential := fun v => (meteredGraph x).potential v.val
  inv a b := by
    rw [projected_some,projected_some,meteredNext_val,meteredPrev_val]
    exact (meteredGraph x).inv a.val b.val
  increase a b edge := by
    have projected := congrArg (Option.map Subtype.val) edge
    rw [meteredNext_val x valid a,Option.map_some] at projected
    exact (meteredGraph x).increase _ _ projected

def wireAddress (x : EndOfPotentialLine.Instance) (v : MeteredVertex x) : Nat := meteredAddress x v.val

def readWireAddress (x : EndOfPotentialLine.Instance) (n : Nat) : Option (MeteredVertex x) :=
  match seen : readMeteredAddress x n with
  | none => none
  | some v => some ⟨v,(readMeteredAddress_sound x n v seen).2⟩

theorem readWireAddress_address (x : EndOfPotentialLine.Instance) (v : MeteredVertex x) :
    readWireAddress x (wireAddress x v) = some v := by
  unfold readWireAddress wireAddress
  have decoded := readMeteredAddress_address x v.val v.property
  split <;> rename_i seen <;> simp_all

theorem wireAddress_read (x : EndOfPotentialLine.Instance) (n : Nat) (v : MeteredVertex x)
    (decoded : readWireAddress x n = some v) : wireAddress x v = n := by
  unfold readWireAddress at decoded
  split at decoded
  · contradiction
  · rename_i a seen
    have same := congrArg Subtype.val (Option.some.inj decoded)
    change a = v.val at same
    change meteredAddress x v.val = n
    rw [← same]
    exact (readMeteredAddress_sound x n a seen).1

theorem wireAddress_injective (x : EndOfPotentialLine.Instance) : Function.Injective (wireAddress x) := by
  intro a b eq
  exact Subtype.ext (meteredAddress_injective x a.val b.val a.property b.property eq)

theorem wireAddress_increases (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : MeteredVertex x)
    (edge : (meteredWireGraph x valid).next a = some b) : wireAddress x a < wireAddress x b := by
  change meteredNext x valid a = some b at edge
  have step := congrArg (Option.map Subtype.val) edge
  rw [meteredNext_val x valid a,Option.map_some] at step
  exact meteredAddress_rises x a.val b.val a.property step

theorem wireGraph_endpoint (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (v : MeteredVertex x)
    (away : wireAddress x v ≠ 0)
    (endpoint : ((meteredWireGraph x valid).next v).isSome ≠ ((meteredWireGraph x valid).prev v).isSome) :
    EndOfPotentialLine.IsSolution x (readIncreasingEndpoint x (vertexWires v.val)) := by
  have awaySource : v.val ≠ .original x.line.zero := fun same => away (by
    unfold wireAddress
    rw [same,meteredAddress_start x valid])
  apply meteredEndpoint_correct x valid v.val v.property awaySource
  rw [← meteredNext_val x valid v,← meteredPrev_val x valid v,Option.isSome_map,Option.isSome_map]
  exact endpoint

def wireGraphStart (x : EndOfPotentialLine.Instance) : MeteredVertex x :=
  ⟨.original x.line.zero,x.line.successor.zero_length⟩

theorem wireGraphStart_address (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    wireAddress x (wireGraphStart x) = 0 := meteredAddress_start x valid

theorem wireGraphStart_ready (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (ready : checkMeteredSource x = none) :
    (meteredWireGraph x valid).prev (wireGraphStart x) = none ∧
      ((meteredWireGraph x valid).next (wireGraphStart x)).isSome = true := by
  obtain ⟨_,before,after⟩ := meteredGraph_source x ready
  let s := wireGraphStart x
  have previous := meteredPrev_val x valid s
  have next := meteredNext_val x valid s
  change (meteredGraph x).prev s.val = none at before
  change ((meteredGraph x).next s.val).isSome = true at after
  rw [before] at previous
  rw [← next,Option.isSome_map] at after
  have empty : meteredPrev x valid s = none := by
    cases h : meteredPrev x valid s
    · rfl
    · simp [h] at previous
  exact ⟨empty,after⟩

theorem readWireAddress_val (x : EndOfPotentialLine.Instance) (n : Nat) :
    (readWireAddress x n).map Subtype.val = readMeteredAddress x n := by
  unfold readWireAddress
  split <;> rename_i chosen <;> exact chosen.symm

theorem meteredWireGraph_next (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : MeteredVertex x) :
    ((meteredWireGraph x valid).next a).map Subtype.val = (meteredGraph x).next a.val := meteredNext_val x valid a

theorem meteredWireGraph_prev (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : MeteredVertex x) :
    ((meteredWireGraph x valid).prev a).map Subtype.val = (meteredGraph x).prev a.val := meteredPrev_val x valid a

end TFNP.MeteredSubdivision
