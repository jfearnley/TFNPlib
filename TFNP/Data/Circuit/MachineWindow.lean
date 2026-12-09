module

public import PTime.TM.Runtime.Code

/-!
# Finite work-tape windows for deterministic circuit simulation

During a clocked run the work heads move at most one position per
step. Store the cells in a fixed window centered at the initial heads.
The clock also bounds the number of symbols written to the output.
-/

namespace TFNP.MachineWindow

open Turing PTime.TM.Runtime

@[expose] public section

structure VisitsWithin {k : Nat} {S : Type} {input : List Bool} (c : Cfg k Bool S input) (elapsed : Nat) : Prop where
  heads : ∀ j, -(elapsed : Int) ≤ c.workTapePos j ∧ c.workTapePos j ≤ elapsed
  blank : ∀ j z, z < -(elapsed : Int) ∨ (elapsed : Int) < z → c.workTapes j z = none
  output : c.output.length ≤ elapsed

theorem VisitsWithin.mono {k : Nat} {S : Type} {input : List Bool} {c : Cfg k Bool S input}
    {elapsed bound : Nat} (within : VisitsWithin c elapsed) (limit : elapsed ≤ bound) :
    VisitsWithin c bound := by
  refine ⟨fun j => ?_, fun i z outside => within.blank i z (by omega), within.output.trans limit⟩
  have h := within.heads j
  omega

theorem VisitsWithin.init {k : Nat} {S : Type} (state : S) (input : List Bool) :
    VisitsWithin (Cfg.init (k := k) state input) 0 := by
  constructor <;> intros <;> simp [Cfg.init]

theorem VisitsWithin.action {k : Nat} {S : Type} {input : List Bool} {c : Cfg k Bool S input}
    {elapsed : Nat} (within : VisitsWithin c elapsed) (action : Action k Bool S) :
    VisitsWithin (action.apply c) (elapsed+1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have old := within.heads j
    have move := abs_le.mp (workTapePos_apply_le action c j)
    omega
  · intro j z outside
    have old := within.heads j
    have different : z ≠ c.workTapePos j := by omega
    have blank := within.blank j z (by omega)
    cases write : (action.workTapes j).1
    · simpa only [Action.apply, write] using blank
    · simpa only [Action.apply, write, Function.update_of_ne different] using blank
  · cases emitted : action.output <;> simp only [Action.apply_output, emitted, List.length_append,
      Option.toList_none, Option.toList_some, List.length_nil, List.length_cons] <;>
        have h := within.output <;> omega

theorem VisitsWithin.step {k : Nat} {S : Type} {input : List Bool} {c : Cfg k Bool S input}
    {elapsed : Nat} (within : VisitsWithin c elapsed) (code : Code k S) :
    VisitsWithin (code.machine.step c) (elapsed+1) := by
  cases state : c.state
  · rw [MultiTapeTM.step_of_halt state]
    exact within.mono (Nat.le_succ _)
  · rw [MultiTapeTM.step_of_state state]
    exact within.action _

structure Window (k : Nat) (S : Type) (input : List Bool) (radius : Nat) where
  state : Option S
  inputPos : Fin (input.length+2)
  heads : Fin k → Fin (2*radius+1)
  cells : Fin k → Fin (2*radius+1) → Option Bool
  output : List Bool

def tapePosition {radius : Nat} (i : Fin (2*radius+1)) : Int := (i.val : Int) - radius

def cellIndex (radius : Nat) (z : Int) : Option (Fin (2*radius+1)) :=
  if h : -(radius : Int) ≤ z ∧ z ≤ radius then some ⟨(z+radius).toNat, by omega⟩ else none

@[simp] theorem cellIndex_tapePosition {radius : Nat} (i : Fin (2*radius+1)) :
    cellIndex radius (tapePosition i) = some i := by
  have inside := i.isLt
  have bounds : -(radius : Int) ≤ tapePosition i ∧ tapePosition i ≤ radius := by unfold tapePosition; omega
  rw [cellIndex, dite_eq_left bounds, Option.some.injEq]
  apply Fin.ext
  change (tapePosition i + radius).toNat = i.val
  unfold tapePosition
  omega

theorem tapePosition_cellIndex {radius : Nat} {z : Int} {i : Fin (2*radius+1)}
    (indexed : cellIndex radius z = some i) : tapePosition i = z := by
  unfold cellIndex at indexed
  split at indexed
  · rename_i bounds
    have values := congrArg Fin.val (Option.some.inj indexed)
    change (z+(radius : Int)).toNat = i.val at values
    unfold tapePosition
    omega
  · cases indexed

theorem tapePosition_injective {radius : Nat} :
    Function.Injective (tapePosition (radius := radius)) := by
  intro i j eq
  exact Option.some.inj ((cellIndex_tapePosition i).symm.trans (eq ▸ cellIndex_tapePosition j))

def Window.cfg {k : Nat} {S : Type} {input : List Bool} {radius : Nat}
    (s : Window k S input radius) : Cfg k Bool S input where
  state := s.state
  inputPos := s.inputPos
  workTapes i z := (cellIndex radius z).bind fun position => s.cells i position
  workTapePos i := tapePosition (s.heads i)
  output := s.output

@[simp] theorem Window.cfg_cell {k : Nat} {S : Type} {input : List Bool} {radius : Nat}
    (s : Window k S input radius) (tape : Fin k) (i : Fin (2*radius+1)) :
    s.cfg.workTapes tape (tapePosition i) = s.cells tape i := by
  simp only [cfg, cellIndex_tapePosition, Option.bind]

def Window.init {k : Nat} {S : Type} (q : S) (input : List Bool) (radius : Nat) :
    Window k S input radius :=
  ⟨some q, 1, fun _ => ⟨radius, by omega⟩, fun _ _ => none, []⟩

theorem Window.init_cfg {k : Nat} {S : Type} (q : S) (input : List Bool) (radius : Nat) :
    (Window.init (k := k) q input radius).cfg = Cfg.init q input := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext i z
    cases indexed : cellIndex radius z <;> simp [cfg, init, indexed, Option.bind]
  · funext i
    simp [cfg, init, tapePosition]
  · rfl

/-- Move a finite head one position. A circuit can implement this by
shifting a one-hot vector, retaining the bit at a saturated endpoint. -/
def slideHead {n : Nat} (i : Fin (n+1)) (move : SignType) : Fin (n+1) :=
  let moved := ((i.val : Int) + (move.cast : Int)).toNat
  ⟨min n moved, (Nat.min_le_left ..).trans_lt (Nat.lt_succ_self _)⟩

theorem tapePosition_slideHead {radius elapsed : Nat} (i : Fin (2*radius+1)) (move : SignType)
    (fits : -(elapsed : Int) ≤ tapePosition i ∧ tapePosition i ≤ elapsed) (room : elapsed < radius) :
    tapePosition (slideHead i move) = tapePosition i + (move.cast : Int) := by
  have movement : (-1 : Int) ≤ move.cast ∧ (move.cast : Int) ≤ 1 := by
    cases move <;> simp [SignType.cast]
  change -(elapsed : Int) ≤ (i.val : Int) - radius ∧ (i.val : Int) - radius ≤ elapsed at fits
  have bounded : ((i.val : Int) + (move.cast : Int)).toNat ≤ 2*radius := by omega
  unfold tapePosition slideHead
  simp only [Nat.min_eq_right bounded]
  omega

def Window.apply {k : Nat} {S : Type} {input : List Bool} {radius : Nat}
    (s : Window k S input radius) (action : Action k Bool S) : Window k S input radius where
  state := action.state
  inputPos := moveInputPos s.inputPos action.inputTape
  heads i := slideHead (s.heads i) (action.workTapes i).2
  cells i := match (action.workTapes i).1 with
    | none => s.cells i
    | some newSymbol => Function.update (s.cells i) (s.heads i) newSymbol
  output := s.output ++ action.output.toList

theorem Window.apply_cfg {k : Nat} {S : Type} {input : List Bool} {radius elapsed : Nat}
    (s : Window k S input radius) (action : Action k Bool S)
    (fits : VisitsWithin s.cfg elapsed) (room : elapsed < radius) :
    (s.apply action).cfg = action.apply s.cfg := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext i z
    cases indexed : cellIndex radius z with
    | none =>
      have outside : z < -(radius : Int) ∨ (radius : Int) < z := by
        unfold cellIndex at indexed
        split at indexed
        · cases indexed
        · omega
      have old := fits.heads i
      have oldPosition : -(elapsed : Int) ≤ tapePosition (s.heads i) ∧ tapePosition (s.heads i) ≤ elapsed := old
      have different : z ≠ tapePosition (s.heads i) := by omega
      cases write : (action.workTapes i).1 <;>
        simp only [cfg, Window.apply, Action.apply, indexed, Option.bind,
          write, Function.update_of_ne different]
    | some j =>
      have zIndex := tapePosition_cellIndex indexed
      subst z
      rw [cfg_cell]
      cases write : (action.workTapes i).1 with
      | none => simp only [Window.apply, Action.apply, write, cfg_cell]
      | some symbol =>
        simp only [Window.apply, Action.apply, write]
        by_cases hit : j = s.heads i
        · subst j
          simp [cfg]
        · have atOther : tapePosition j ≠ tapePosition (s.heads i) := fun eq => hit (tapePosition_injective eq)
          rw [Function.update_of_ne hit, Function.update_of_ne (show tapePosition j ≠ s.cfg.workTapePos i from atOther), cfg_cell]
  · funext i
    exact tapePosition_slideHead _ _ (fits.heads i) room
  · rfl

def Window.step {k : Nat} {S : Type} {input : List Bool} {radius : Nat}
    (code : Code k S) (s : Window k S input radius) : Window k S input radius :=
  match s.state with
  | none => s
  | some q => s.apply (code.transition q s.cfg.inputSymbol (fun j => s.cells j (s.heads j)))

theorem Window.step_cfg {k : Nat} {S : Type} {input : List Bool} {radius elapsed : Nat}
    (code : Code k S) (s : Window k S input radius) (fits : VisitsWithin s.cfg elapsed) (room : elapsed < radius) :
    (s.step code).cfg = code.machine.step s.cfg := by
  cases state : s.state
  · rw [step, state, MultiTapeTM.step_of_halt (show s.cfg.state = none from state)]
  · rename_i q
    rw [step, state, MultiTapeTM.step_of_state (show s.cfg.state = some q from state)]
    simp only [Code.machine, MultiTapeTM.tr_ofTr]
    rw [s.apply_cfg _ fits room]
    have reads : (fun j => s.cells j (s.heads j)) = s.cfg.workTapeSymbols := by
      funext j
      exact (s.cfg_cell j (s.heads j)).symm
    rw [reads]

theorem Window.run_cfg {k : Nat} {S : Type} (code : Code k S) (input : List Bool) (radius elapsed : Nat)
    (within : elapsed ≤ radius) :
    (((Window.step code)^[elapsed]) (Window.init code.entry input radius)).cfg =
      code.run elapsed (Cfg.init code.entry input) := by
  rw [Code.run_eq]
  have reach (t : Nat) (bound : t ≤ radius) :
      let state := (Window.step code)^[t] (Window.init code.entry input radius)
      state.cfg = code.machine.step^[t] (Cfg.init code.entry input) ∧ VisitsWithin state.cfg t := by
    induction t with
    | zero =>
      simp only [Function.iterate_zero, id_eq, init_cfg]
      exact ⟨trivial, VisitsWithin.init _ _⟩
    | succ t ih =>
      have facts := ih (Nat.le_of_succ_le bound)
      simp only [Function.iterate_succ_apply']
      refine ⟨?_, ?_⟩
      · rw [step_cfg code _ facts.2 (Nat.lt_of_succ_le bound), facts.1]
      · rw [step_cfg code _ facts.2 (Nat.lt_of_succ_le bound)]
        exact facts.2.step code
  exact (reach elapsed within).1

end

end TFNP.MachineWindow
