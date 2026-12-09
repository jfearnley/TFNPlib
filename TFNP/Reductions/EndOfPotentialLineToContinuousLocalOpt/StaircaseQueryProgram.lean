import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSide

/-! # Executable metered-graph queries for the circuit synthesis -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath Kuhn

/-- A decoded address consists of the tail's bits and an optional clock.
The absent clock denotes an original vertex. -/
abbrev QueryVertex := Bits × Option Nat

def QueryVertex.toVertex (v : QueryVertex) : Vertex Bits :=
  match v.2 with
  | none => .original v.1
  | some tick => .between v.1 tick

def queryAddress (input : EndOfPotentialLine.Instance × QueryVertex) : Nat :=
  let (x,v) := input
  match v.2 with
  | none => meteredStride x*x.value v.1 + 2*readSlot v.1
  | some tick => meteredStride x*tick + (2*readSlot v.1+1)

def queryDecode (input : EndOfPotentialLine.Instance × Nat) : Option QueryVertex :=
  let (x,n) := input
  let stride := meteredStride x
  let bits := bitsAt x.line ((n%stride)/2)
  let rank := n/stride
  if n%2 == 1 then some (bits,some rank)
  else if x.value bits == rank then some (bits,none) else none

def queryNext (input : EndOfPotentialLine.Instance × QueryVertex) : Option QueryVertex :=
  let (x,v) := input
  let (tail,tag) := v
  match increasingNext (x,tail) with
  | none => none
  | some head =>
    let fromRank := x.value tail
    let toRank := x.value head
    match tag with
    | none => if fromRank+1 == toRank then some (head,none) else some (tail,some (fromRank+1))
    | some tick =>
      if fromRank < tick && tick < toRank then
        if tick+1 == toRank then some (head,none) else some (tail,some (tick+1))
      else none

def queryPrevious (input : EndOfPotentialLine.Instance × QueryVertex) : Option QueryVertex :=
  let (x,v) := input
  let (bits,tag) := v
  match tag with
  | none =>
    match increasingPrev (x,bits) with
    | none => none
    | some tail =>
      let fromRank := x.value tail
      let toRank := x.value bits
      if fromRank+1 == toRank then some (tail,none) else some (tail,some (toRank-1))
  | some tick =>
    match increasingNext (x,bits) with
    | none => none
    | some head =>
      let fromRank := x.value bits
      let toRank := x.value head
      if fromRank < tick && tick < toRank then
        if fromRank+1 == tick then some (bits,none) else some (bits,some (tick-1))
      else none

theorem queryAddress_correct (x : EndOfPotentialLine.Instance) (v : QueryVertex) :
    queryAddress (x,v) = meteredAddress x v.toVertex := by
  rcases v with ⟨bits,tag⟩
  cases tag <;> rfl

theorem queryDecode_correct (x : EndOfPotentialLine.Instance) (n : Nat) :
    (queryDecode (x,n)).map QueryVertex.toVertex = readMeteredAddress x n := by
  unfold queryDecode readMeteredAddress
  dsimp only
  split <;> try rfl
  split <;> rfl

theorem queryNext_correct (x : EndOfPotentialLine.Instance) (v : QueryVertex) :
    (queryNext (x,v)).map QueryVertex.toVertex = (meteredGraph x).next v.toVertex := by
  rcases v with ⟨bits,tag⟩
  change _ = directionNext (increasingGraph x) _
  cases tag with
  | none =>
    cases chosen : increasingNext (x,bits) with
    | none => simp [queryNext,QueryVertex.toVertex,directionNext,increasingGraph,chosen]
    | some head =>
      by_cases eq : x.value bits+1 = x.value head <;>
        simp [queryNext,QueryVertex.toVertex,directionNext,increasingGraph,chosen,beq_iff_eq,eq]
  | some tick =>
    cases chosen : increasingNext (x,bits) with
    | none => simp [queryNext,QueryVertex.toVertex,directionNext,increasingGraph,chosen]
    | some head =>
      by_cases interval : x.value bits < tick ∧ tick < x.value head <;>
        by_cases eq : tick+1 = x.value head <;>
        simp [queryNext,QueryVertex.toVertex,directionNext,increasingGraph,chosen,beq_iff_eq,interval,eq]

theorem queryPrevious_correct (x : EndOfPotentialLine.Instance) (v : QueryVertex) :
    (queryPrevious (x,v)).map QueryVertex.toVertex = (meteredGraph x).prev v.toVertex := by
  rcases v with ⟨bits,tag⟩
  change _ = directionPrev (increasingGraph x) _
  cases tag with
  | none =>
    cases chosen : increasingPrev (x,bits) with
    | none => simp [queryPrevious,QueryVertex.toVertex,directionPrev,increasingGraph,chosen]
    | some tail =>
      by_cases eq : x.value tail+1 = x.value bits <;>
        simp [queryPrevious,QueryVertex.toVertex,directionPrev,increasingGraph,chosen,beq_iff_eq,eq]
  | some tick =>
    cases chosen : increasingNext (x,bits) with
    | none => simp [queryPrevious,QueryVertex.toVertex,directionPrev,increasingGraph,chosen]
    | some head =>
      by_cases interval : x.value bits < tick ∧ tick < x.value head <;>
        by_cases eq : x.value bits+1 = tick <;>
        simp [queryPrevious,QueryVertex.toVertex,directionPrev,increasingGraph,chosen,beq_iff_eq,interval,eq]

def queryEast (input : EndOfPotentialLine.Instance × GridPoint) : Bool :=
  let (x,p) := input
  match queryDecode (x,p.y) with
  | none => false
  | some tail =>
    match queryNext (x,tail) with
    | none => false
    | some head => p.y ≤ p.x && p.x < queryAddress (x,head)

def queryNorth (input : EndOfPotentialLine.Instance × GridPoint) : Bool :=
  let (x,p) := input
  match queryDecode (x,p.x) with
  | none => false
  | some head =>
    match queryPrevious (x,head) with
    | none => false
    | some tail => queryAddress (x,tail) ≤ p.y && p.y < p.x

theorem queryEast_correct (x : EndOfPotentialLine.Instance) (p : GridPoint) :
    queryEast (x,p) = staircaseEast x p := by
  unfold queryEast staircaseEast horizontalStaircase
  dsimp only
  rw [← queryDecode_correct]
  cases decoded : queryDecode (x,p.y) with
  | none => rfl
  | some tail =>
    simp only [Option.map_some,Option.bind_some,← queryNext_correct]
    cases chosen : queryNext (x,tail) with
    | none => rfl
    | some head =>
      simp only [Option.map_some,queryAddress_correct,beq_self_eq_true,Bool.true_and]
      by_cases hi : p.x < meteredAddress x head.toVertex
      · have next : p.x+1 ≤ meteredAddress x head.toVertex := hi
        simp [hi,next]
      · have after : ¬p.x+1 ≤ meteredAddress x head.toVertex := hi
        simp [hi,after]

theorem queryNorth_correct (x : EndOfPotentialLine.Instance) (p : GridPoint) :
    queryNorth (x,p) = staircaseNorth x p := by
  unfold queryNorth staircaseNorth verticalStaircase
  dsimp only
  rw [← queryDecode_correct]
  cases decoded : queryDecode (x,p.x) with
  | none => rfl
  | some head =>
    simp only [Option.map_some,Option.bind_some,← queryPrevious_correct]
    cases chosen : queryPrevious (x,head) with
    | none => rfl
    | some tail =>
      simp only [Option.map_some,queryAddress_correct,beq_self_eq_true,Bool.true_and]
      by_cases hi : p.y < p.x
      · have next : p.y+1 ≤ p.x := hi
        simp [hi,next]
      · have after : ¬p.y+1 ≤ p.x := hi
        simp [hi,after]

end TFNP.MeteredSubdivision
