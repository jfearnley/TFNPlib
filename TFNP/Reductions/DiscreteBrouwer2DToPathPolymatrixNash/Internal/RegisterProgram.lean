import TFNP.Data.Rational

/-!
# Bounded arithmetic programs for two-dimensional Brouwer

An instruction writes one of eight registers. Every other register is
copied unchanged to the next level. The input and the output each use
the first two registers. Two additional return wires in the game are
reserved for equating the final outputs with the initial inputs.

## Reference

Deligkas, Fearnley and Savani, §4 of
[Path Polymatrix Games are PPAD-hard](https://arxiv.org/html/2002.12119v2#S4).
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram

open PTime.Encoding

inductive Gate where
  | constant (value : Rational)
  | copy (source : Nat)
  | add (left right : Nat)
  | sub (left right : Nat)
  | scale (factor : Rational) (source : Nat)
  deriving Repr, BinaryEncoding

structure Step where
  target : Nat
  gate : Gate
  deriving Repr, BinaryEncoding

abbrev Program := List Step
abbrev State := Nat → Rat

def clip (x : Rat) : Rat := min (max x 0) 1

def Gate.eval (s : State) : Gate → Rat
  | .constant v => clip v.toRat
  | .copy i => clip (s i)
  | .add i j => clip (s i + s j)
  | .sub i j => clip (s i - s j)
  | .scale factor i => clip (factor.toRat * s i)

/-- The gate for register `i` in a layer. An instruction aimed outside the
eight registers leaves the layer unchanged. Circuit builders use targets
in range. -/
def Step.gateAt (step : Step) (i : Nat) : Gate :=
  if step.target == i then step.gate else .copy i

def Step.run (s : State) (step : Step) : State :=
  fun i => if i < 8 then (step.gateAt i).eval s else 0

def initial (x y : Rat) : State := fun i => if i = 0 then x else if i = 1 then y else 0

def run (p : Program) (s : State) : State := p.foldl Step.run s

theorem clip_inUnit (x : Rat) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (le_max_right x 0) (by decide), min_le_right ..⟩

theorem clip_eq_of_inUnit {x : Rat} (lower : 0 ≤ x) (upper : x ≤ 1) : clip x = x := by
  rw [clip, max_eq_left lower, min_eq_left upper]

theorem step_at (s : State) (step : Step) (inside : step.target < 8) :
    step.run s step.target = step.gate.eval s := by
  simp [Step.run, inside, Step.gateAt]

theorem step_other (s : State) (step : Step) (i : Nat)
    (inside : i < 8) (other : i ≠ step.target) (lower : 0 ≤ s i) (upper : s i ≤ 1) :
    step.run s i = s i := by
  simp [Step.run, inside, Step.gateAt, other.symm, Gate.eval, clip_eq_of_inUnit lower upper]

theorem step_inUnit (s : State) (step : Step) (i : Nat) :
    0 ≤ step.run s i ∧ step.run s i ≤ 1 := by
  by_cases inside : i < 8
  · simp only [Step.run, inside, ↓reduceIte]
    cases step.gateAt i <;> exact clip_inUnit _
  · simp [Step.run, inside]

theorem run_append (p q : Program) (s : State) : run (p ++ q) s = run q (run p s) := by
  simp [run, List.foldl_append]

def InUnit (s : State) : Prop := ∀ i, 0 ≤ s i ∧ s i ≤ 1

theorem run_inUnit (p : Program) (s : State) (bounds : InUnit s) : InUnit (run p s) := by
  induction p generalizing s with
  | nil => exact bounds
  | cons step rest ih =>
    change InUnit (run rest (step.run s))
    exact ih _ (step_inUnit s step)

theorem run_preserves (p : Program) (s : State) (bounds : InUnit s) (i : Nat) (inside : i < 8)
    (unused : ∀ step ∈ p, step.target ≠ i) : run p s i = s i := by
  induction p generalizing s with
  | nil => rfl
  | cons step rest ih =>
    change run rest (step.run s) i = s i
    have different : step.target ≠ i := unused step (List.mem_cons_self ..)
    have unusedRest (st : Step) (mem : st ∈ rest) : st.target ≠ i :=
      unused st (List.mem_cons_of_mem _ mem)
    rw [ih _ (step_inUnit s step) unusedRest,
      step_other _ _ _ inside different.symm (bounds i).1 (bounds i).2]

theorem clip_clip (x : Rat) : clip (clip x) = clip x :=
  clip_eq_of_inUnit (clip_inUnit x).1 (clip_inUnit x).2

/-- Iterating local gate equations is enough to identify the last layer. -/
theorem run_eq_of_layerEquations (p : Program) (s : State) (layers : Nat → State)
    (start : layers 0 = s)
    (next : ∀ i (hi : i < p.length), layers (i + 1) = p[i].run (layers i)) :
    layers p.length = run p s := by
  induction p generalizing s layers with
  | nil => simpa [run] using start
  | cons step rest ih =>
    have first := next 0 (by simp)
    have shifted : ∀ i (hi : i < rest.length),
        layers ((i + 1) + 1) = rest[i].run (layers (i + 1)) := by
      intro i hi
      exact next (i+1) (by simp; omega)
    simpa [run] using ih (run [step] s) (fun i => layers (i + 1)) (by simpa [start, run] using first) shifted

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.RegisterProgram
