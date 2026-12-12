import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockReadiness

/-! # Relate a fold of emitted blocks to its local gate equations -/

namespace TFNP.QuadraticKKT.Backpropagation

structure ScheduledBlock (α : Type) where
  item : α
  start : Nat
  block : ClippedBlock

def scheduleBlocks {α : Type} (build : α → Nat → ClippedBlock) :
    List α → Nat → List (ScheduledBlock α) × Nat
  | [],base => ([],base)
  | item::rest,base =>
    let block := build item base
    let tail := scheduleBlocks build rest block.next
    (⟨item,base,block⟩::tail.1,tail.2)

theorem scheduleBlocks_fold {α : Type} (build : α → Nat → ClippedBlock) (items : List α)
    (initial : List AffineGate × Nat × List Nat) :
    let schedule := scheduleBlocks build items initial.2.1
    items.foldl (fun state item =>
      let b := build item state.2.1
      (state.1++b.gates,b.next,state.2.2++[b.output])) initial =
      (initial.1++schedule.1.flatMap (fun s => s.block.gates),schedule.2,
        initial.2.2++schedule.1.map (fun s => s.block.output)) := by
  induction items generalizing initial with
  | nil => simp [scheduleBlocks]
  | cons item rest ih =>
    rw [List.foldl_cons,ih]
    simp only [scheduleBlocks,List.flatMap_cons,List.map_cons,List.append_assoc,List.singleton_append]

theorem scheduleBlocks_next {α : Type} (build : α → Nat → ClippedBlock) (items : List α) (base : Nat)
    (ready : ∀ a ∈ items, ∀ start, base ≤ start → BlockReady start (build a start)) :
    let schedule := scheduleBlocks build items base
    schedule.2 = base+(schedule.1.flatMap fun s => s.block.gates).length := by
  induction items generalizing base with
  | nil => simp [scheduleBlocks]
  | cons item rest ih =>
    let head := build item base
    let tail := scheduleBlocks build rest head.next
    have layout : BlockReady base head := ready item List.mem_cons_self base le_rfl
    have later : tail.2 = head.next+(tail.1.flatMap fun s => s.block.gates).length :=
      ih head.next (fun a mem start after =>
        ready a (List.mem_cons_of_mem _ mem) start (layout.start_le.trans after))
    change tail.2 = base+(head.gates++tail.1.flatMap (fun s => s.block.gates)).length
    rw [later,layout.next,List.length_append,Nat.add_assoc]

theorem scheduleBlocks_equations {α : Type} (build : α → Nat → ClippedBlock) (items : List α)
    (base : Nat) (v offset : Nat → Rat)
    (ready : ∀ a ∈ items, ∀ start, base ≤ start → BlockReady start (build a start))
    (steps : GateEquations v offset base ((scheduleBlocks build items base).1.flatMap fun s => s.block.gates)) :
    ∀ part ∈ (scheduleBlocks build items base).1, GateEquations v offset part.start part.block.gates := by
  induction items generalizing base with
  | nil => simp [scheduleBlocks]
  | cons item rest ih =>
    let b := build item base
    let head : ScheduledBlock α := ⟨item,base,b⟩
    let tail := scheduleBlocks build rest b.next
    have layout : BlockReady base b := ready item List.mem_cons_self base le_rfl
    change GateEquations v offset base (head.block.gates ++ tail.1.flatMap (fun s => s.block.gates)) at steps
    obtain ⟨first,later⟩ := steps.split
    have nextEq : b.next = base+head.block.gates.length := layout.next
    rw [← nextEq] at later
    intro s mem
    change s ∈ head::tail.1 at mem
    rcases List.mem_cons.mp mem with rfl | remaining
    · exact first
    · exact ih b.next (fun a mem start after =>
        ready a (List.mem_cons_of_mem _ mem) start (layout.start_le.trans after)) later s remaining

theorem scheduleBlocks_uniform {α : Type} (build : α → Nat → ClippedBlock) (items : List α) (base width : Nat)
    (next : ∀ a ∈ items, ∀ start, (build a start).next = start+width) :
    (scheduleBlocks build items base).1 =
      items.zipIdx.map (fun a => ⟨a.1,base+a.2*width,build a.1 (base+a.2*width)⟩) := by
  induction items generalizing base with
  | nil => rfl
  | cons item rest ih =>
    have first := next item List.mem_cons_self base
    rw [scheduleBlocks,first,List.zipIdx_cons,List.map_cons]
    simp only [Nat.zero_mul,Nat.add_zero]
    congr 1
    rw [ih (base+width) (fun a mem start => next a (List.mem_cons_of_mem _ mem) start)]
    rw [List.zipIdx_succ,List.map_map]
    apply List.map_congr_left
    intro a _
    have shift : base+width+a.2*width = base+(a.2+1)*width := by ring
    simp only [Function.comp_apply,shift]

theorem scheduleBlocks_items {α : Type} (build : α → Nat → ClippedBlock) (items : List α) (base : Nat) :
    (scheduleBlocks build items base).1.map ScheduledBlock.item = items := by
  induction items generalizing base with
  | nil => rfl
  | cons a rest ih => simp only [scheduleBlocks,List.map_cons,ih]

theorem scheduleBlocks_length {α : Type} (build : α → Nat → ClippedBlock) (items : List α) (base : Nat) :
    (scheduleBlocks build items base).1.length = items.length := by
  simpa only [List.length_map] using congrArg List.length (scheduleBlocks_items build items base)

theorem scheduleBlocks_entry {α : Type} (build : α → Nat → ClippedBlock) (items : List α) (base : Nat)
    (ready : ∀ a ∈ items, ∀ start, base ≤ start → BlockReady start (build a start)) :
    let schedule := scheduleBlocks build items base
    ∀ part ∈ schedule.1, base ≤ part.start ∧ part.block = build part.item part.start ∧ part.block.output < schedule.2 := by
  induction items generalizing base with
  | nil => simp only [scheduleBlocks,List.not_mem_nil,false_implies,implies_true]
  | cons a rest ih =>
    let b := build a base
    let tail := scheduleBlocks build rest b.next
    have layout : BlockReady base b := ready a List.mem_cons_self base le_rfl
    have remaining (z : α) (mem : z ∈ rest) (start : Nat) (later : b.next ≤ start) :
        BlockReady start (build z start) :=
      ready z (List.mem_cons_of_mem _ mem) start (layout.start_le.trans later)
    have next : tail.2 = b.next+(tail.1.flatMap fun s => s.block.gates).length :=
      scheduleBlocks_next build rest b.next remaining
    dsimp only
    intro part present
    change part ∈ (⟨a,base,b⟩ : ScheduledBlock α)::tail.1 at present
    rcases List.mem_cons.mp present with rfl | member
    · exact ⟨le_rfl,rfl,layout.output.trans_le (by change b.next ≤ tail.2; rw [next]; exact Nat.le_add_right ..)⟩
    · obtain ⟨bound,shape,out⟩ := ih b.next remaining part member
      exact ⟨layout.start_le.trans bound,shape,out⟩

end TFNP.QuadraticKKT.Backpropagation
