import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.MeteredSubdivision
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.PathCompression

/-!
# Connect the sources of mirrored paths through a partial matching

The reverse and forward copies of each ordinary source are joined directly.
At the distinguished source, the matching joins the reverse copies to the
forward copies. The extra pigeon supplies the designated starting vertex.

## References

Göös et al. use mirrored paths in Lemma 4 of
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
The two ranges of potentials allow the ordinary bridges at arbitrary levels.
-/

namespace TFNP.MirroredPaths

open MeteredSubdivision PathCompression

inductive Node (holes : Nat) (α : Type) where
  | start
  | forward (copy : Fin holes) (vertex : α)
  | reverse (copy : Fin holes) (vertex : α)
  deriving DecidableEq, Repr

variable {holes : Nat} {α : Type} [DecidableEq α]

def successor (g : PotentialGraph α) (m : Matching holes) (source : α) : Node holes α → Option (Node holes α)
  | .start => (m.next (Fin.last holes)).map fun copy => .forward copy source
  | .forward copy v => (g.next v).map (.forward copy)
  | .reverse copy v =>
    match g.prev v with
    | some p => some (.reverse copy p)
    | none =>
      if (g.next v).isSome then
        if v = source then (m.next copy.castSucc).map (fun target => .forward target source)
        else some (.forward copy v)
      else none

def predecessor (g : PotentialGraph α) (m : Matching holes) (source : α) : Node holes α → Option (Node holes α)
  | .start => none
  | .reverse copy v => (g.next v).map (.reverse copy)
  | .forward copy v =>
    match g.prev v with
    | some p => some (.forward copy p)
    | none =>
      if (g.next v).isSome then
        if v = source then (m.prev copy).map fun pigeon =>
          if inside : pigeon.val < holes then .reverse ⟨pigeon.val,inside⟩ source else .start
        else some (.reverse copy v)
      else none

def rank (limit : Nat) (potential : α → Nat) : Node holes α → Nat
  | .start => 0
  | .reverse _ v => limit+1-potential v
  | .forward _ v => limit+2+potential v

theorem successor_predecessor (g : PotentialGraph α) (m : Matching holes) (source : α)
    (sourceBefore : g.prev source = none) (sourceAfter : (g.next source).isSome = true)
    (a b : Node holes α) (edge : successor g m source a = some b) : predecessor g m source b = some a := by
  cases a with
  | start =>
    cases matched : m.next (Fin.last holes) with
    | none => simp [successor,matched] at edge
    | some copy =>
      obtain rfl : Node.forward copy source = b := by
        simpa only [successor,matched,Option.map_some,Option.some.injEq] using edge
      have back := (m.inverse _ _).mp matched
      simp [predecessor,sourceBefore,sourceAfter,back]
  | forward copy v =>
    cases step : g.next v with
    | none => simp [successor,step] at edge
    | some q =>
      obtain rfl : Node.forward copy q = b := by
        simpa only [successor,step,Option.map_some,Option.some.injEq] using edge
      have back := (g.inv v q).mp step
      simp [predecessor,back]
  | reverse copy v =>
    cases step : g.prev v with
    | some p =>
      obtain rfl : Node.reverse copy p = b := by
        simpa only [successor,step,Option.some.injEq] using edge
      have back := (g.inv p v).mpr step
      simp [predecessor,back]
    | none =>
      by_cases after : (g.next v).isSome = true
      · by_cases special : v = source
        · subst v
          cases matched : m.next copy.castSucc with
          | none => simp [successor,step,after,matched] at edge
          | some target =>
            obtain rfl : Node.forward target source = b := by
              simpa only [successor,step,after,↓reduceIte,matched,Option.map_some,Option.some.injEq] using edge
            have back := (m.inverse _ _).mp matched
            simp [predecessor,step,after,back,copy.isLt]
        · obtain rfl : Node.forward copy v = b := by
            simpa only [successor,step,after,special,↓reduceIte,Option.some.injEq] using edge
          simp [predecessor,step,after,special]
      · simp [successor,step,after] at edge

theorem predecessor_successor (g : PotentialGraph α) (m : Matching holes) (source : α)
    (sourceBefore : g.prev source = none) (sourceAfter : (g.next source).isSome = true)
    (a b : Node holes α) (edge : predecessor g m source b = some a) : successor g m source a = some b := by
  cases b with
  | start => contradiction
  | reverse copy v =>
    cases step : g.next v with
    | none => simp [predecessor,step] at edge
    | some q =>
      obtain rfl : Node.reverse copy q = a := by
        simpa only [predecessor,step,Option.map_some,Option.some.injEq] using edge
      have back := (g.inv v q).mp step
      simp [successor,back]
  | forward copy v =>
    cases step : g.prev v with
    | some p =>
      obtain rfl : Node.forward copy p = a := by
        simpa only [predecessor,step,Option.some.injEq] using edge
      have back := (g.inv p v).mpr step
      simp [successor,back]
    | none =>
      by_cases after : (g.next v).isSome = true
      · by_cases special : v = source
        · subst v
          cases matched : m.prev copy with
          | none => simp [predecessor,step,after,matched] at edge
          | some pigeon =>
            have forward := (m.inverse _ _).mpr matched
            by_cases regular : pigeon.val < holes
            · let origin : Fin holes := ⟨pigeon.val,regular⟩
              obtain rfl : Node.reverse origin source = a := by
                simpa only [predecessor,step,after,↓reduceIte,matched,Option.map_some,
                  dite_eq_left regular,Option.some.injEq] using edge
              have eq : origin.castSucc = pigeon := Fin.ext rfl
              simp [successor,sourceBefore,sourceAfter,eq,forward]
            · obtain rfl : (Node.start : Node holes α) = a := by
                simpa only [predecessor,step,after,↓reduceIte,matched,Option.map_some,
                  dite_eq_right regular,Option.some.injEq] using edge
              have eq : Fin.last holes = pigeon := Fin.ext (by have := pigeon.isLt; simp; omega)
              simp [successor,eq,forward]
        · obtain rfl : Node.reverse copy v = a := by
            simpa only [predecessor,step,after,special,↓reduceIte,Option.some.injEq] using edge
          simp [successor,step,after,special]
      · simp [predecessor,step,after] at edge

omit [DecidableEq α] in
private theorem original_next_bound (g : PotentialGraph α) (a b : α)
    (edge : g.prev a = some b) : g.potential b < g.potential a :=
  g.increase _ _ ((g.inv b a).mpr edge)

theorem successor_increasing (g : PotentialGraph α) (m : Matching holes) (source : α)
    (limit : Nat) (bounded : ∀ v, g.potential v ≤ limit) (a b : Node holes α)
    (edge : successor g m source a = some b) : rank limit g.potential a < rank limit g.potential b := by
  cases a with
  | start =>
    cases step : m.next (Fin.last holes) with
    | none => simp [successor,step] at edge
    | some copy =>
      obtain rfl : Node.forward copy source = b := by simpa only [successor,step,Option.map_some,Option.some.injEq] using edge
      simp [rank]
  | forward copy v =>
    cases step : g.next v with
    | none => simp [successor,step] at edge
    | some q =>
      obtain rfl : Node.forward copy q = b := by simpa only [successor,step,Option.map_some,Option.some.injEq] using edge
      have rise := g.increase _ _ step
      simp only [rank]
      omega
  | reverse copy v =>
    cases step : g.prev v with
    | some p =>
      obtain rfl : Node.reverse copy p = b := by simpa only [successor,step,Option.some.injEq] using edge
      have rise := original_next_bound g v p step
      have bound := bounded v
      simp only [rank]
      omega
    | none =>
      have ascending (copy : Fin holes) (q : α) : rank limit g.potential (.reverse copy v) <
          rank limit g.potential (.forward copy q) := by simp only [rank]; omega
      by_cases next : (g.next v).isSome = true
      · by_cases special : v = source
        · subst v
          cases matchEdge : m.next copy.castSucc with
          | none => simp [successor,step,next,matchEdge] at edge
          | some target =>
            have result : Node.forward target source = b := by
              simpa only [successor,step,next,↓reduceIte,matchEdge,Option.map_some,Option.some.injEq] using edge
            rw [← result]
            simp only [rank]
            omega
        · have result : Node.forward copy v = b := by
            simpa only [successor,step,next,special,↓reduceIte,Option.some.injEq] using edge
          rw [← result]
          exact ascending copy v
      · simp [successor,step,next] at edge

/-- Give the joined copies a single increasing potential. -/
def build (g : PotentialGraph α) (m : Matching holes) (source : α)
    (sourceBefore : g.prev source = none) (sourceAfter : (g.next source).isSome = true)
    (limit : Nat) (bounded : ∀ v, g.potential v ≤ limit) : PotentialGraph (Node holes α) where
  next := successor g m source
  prev := predecessor g m source
  potential := rank limit g.potential
  inv a b := ⟨successor_predecessor g m source sourceBefore sourceAfter a b,
    predecessor_successor g m source sourceBefore sourceAfter a b⟩
  increase := successor_increasing g m source limit bounded

theorem start_ready (g : PotentialGraph α) (m : Matching holes) (source : α) (limit : Nat)
    (wired : (m.next (Fin.last holes)).isSome = true) :
    predecessor g m source .start = none ∧ (successor g m source .start).isSome = true ∧
      rank limit g.potential (.start : Node holes α) = 0 := by
  simp [predecessor,successor,rank,wired]

/-- At an unbalanced copy, either the vertex is an original sink or the
matching port at that copy is missing. -/
def endpointCause (g : PotentialGraph α) (m : Matching holes) : Node holes α → Prop
  | .start => False
  | .forward copy v => ((g.prev v).isSome = true ∧ g.next v = none) ∨ (g.prev v = none ∧ m.prev copy = none)
  | .reverse copy v => ((g.prev v).isSome = true ∧ g.next v = none) ∨ (g.prev v = none ∧ m.next copy.castSucc = none)

theorem endpoint_at_copy (g : PotentialGraph α) (m : Matching holes) (source : α)
    (a : Node holes α) (notStart : a ≠ .start)
    (unbalanced : (successor g m source a).isSome ≠ (predecessor g m source a).isSome) :
    endpointCause g m a := by
  cases a with
  | start => exact (notStart rfl).elim
  | forward copy v =>
    cases before : g.prev v with
    | some u =>
      cases after : g.next v with
      | some w => simp [successor,predecessor,before,after] at unbalanced
      | none => exact Or.inl ⟨by simp [before],after⟩
    | none =>
      cases after : g.next v with
      | none => simp [successor,predecessor,before,after] at unbalanced
      | some w =>
        by_cases special : v = source
        · subst v
          cases absent : m.prev copy with
          | none => exact Or.inr ⟨before,absent⟩
          | some i => simp [successor,predecessor,before,after,absent] at unbalanced
        · simp [successor,predecessor,before,after,special] at unbalanced
  | reverse copy v =>
    cases before : g.prev v with
    | some u =>
      cases after : g.next v with
      | some w => simp [successor,predecessor,before,after] at unbalanced
      | none => exact Or.inl ⟨by simp [before],after⟩
    | none =>
      cases after : g.next v with
      | none => simp [successor,predecessor,before,after] at unbalanced
      | some w =>
        by_cases special : v = source
        · subst v
          cases absent : m.next copy.castSucc with
          | none => exact Or.inr ⟨before,absent⟩
          | some i => simp [successor,predecessor,before,after,absent] at unbalanced
        · simp [successor,predecessor,before,after,special] at unbalanced

theorem endpoint (g : PotentialGraph α) (m : Matching holes) (source : α)
    (a : Node holes α) (notStart : a ≠ .start)
    (unbalanced : (successor g m source a).isSome ≠ (predecessor g m source a).isSome) :
    (∃ v, (g.prev v).isSome = true ∧ g.next v = none) ∨
      (∃ i, m.next i = none) ∨ (∃ j, m.prev j = none) := by
  have cause := endpoint_at_copy g m source a notStart unbalanced
  cases a with
  | start => exact cause.elim
  | forward copy v =>
    rcases cause with sink | absent
    · exact Or.inl ⟨v,sink⟩
    · exact Or.inr (Or.inr ⟨copy,absent.2⟩)
  | reverse copy v =>
    rcases cause with sink | absent
    · exact Or.inl ⟨v,sink⟩
    · exact Or.inr (Or.inl ⟨copy.castSucc,absent.2⟩)

end TFNP.MirroredPaths
