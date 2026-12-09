import TFNP.Reductions.EndOfLineToStrongSperner.SnakeLabels
import TFNP.Reductions.EndOfLineToStrongSperner.GridBoxes
import TFNP.Reductions.EndOfLineToStrongSperner.FoldSchedule

/-! # Recover a diameter-one sample across a capped grid fold -/

namespace TFNP.PlanarPath

variable {Other Axis : Type}

def clippedFoldSample (step : FoldStep) (p : GridPoint × Other) : Nat × Other :=
  (min step.originalLast (snakeDecode step.chunk p.1),p.2)

def clippedFoldLabels (step : FoldStep) (old : Nat × Other → Axis → Bool)
    (cap : GridPoint × Other → Axis → Bool) (p : GridPoint × Other) : Option Axis → Bool :=
  foldLabels step.chunk (fun q => old (min step.originalLast q.1,q.2)) cap p

/-- A covering sample projects to a covering sample for the old axes.
Coordinates that the fold does not change may carry any point data. -/
theorem clippedFold_recovers (step : FoldStep) (side : 3 ≤ step.chunk)
    (old : Nat × Other → Axis → Bool) (cap : GridPoint × Other → Axis → Bool)
    (samples : List (GridPoint × Other))
    (bounds : ∀ p ∈ samples, p.1.x ≤ step.chunk+2 ∧ p.1.y ≤ 7)
    (near : ∀ p ∈ samples, ∀ q ∈ samples, closeGridPoints p.1 q.1)
    (covers : signCovering (clippedFoldLabels step old cap) samples) :
    signCovering old (samples.map (clippedFoldSample step)) ∧
      ∀ p ∈ samples.map (clippedFoldSample step),
        p.1 ≤ step.originalLast ∧ ∀ q ∈ samples.map (clippedFoldSample step), p.1 ≤ q.1+1 := by
  let points := samples.map Prod.fst
  let lower := cellLower points
  have nonempty : points ≠ [] := by
    obtain ⟨p,hp,_⟩ := (covers none).1
    have seen := List.mem_map_of_mem (f := Prod.fst) hp
    intro empty
    change p.1 ∈ points at seen
    simp only [empty,List.not_mem_nil] at seen
  have localNear : ∀ p ∈ points, ∀ q ∈ points, closeGridPoints p q := by
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact near p hp q hq
  have fits (p : GridPoint × Other) (hp : p ∈ samples) :=
    cellLower_fits points nonempty localNear p.1 (List.mem_map_of_mem hp)
  let x := min lower.x (step.chunk+1)
  let y := min lower.y 6
  have insideX : x < step.chunk+2 := (min_le_right ..).trans_lt (Nat.lt_succ_self _)
  have insideY : y < 7 := (min_le_right ..).trans_lt (by decide)
  have square (p : GridPoint × Other) (hp : p ∈ samples) : inSnakeSquare x y p.1 := by
    have h := fits p hp
    change lower.x ≤ p.1.x ∧ p.1.x ≤ lower.x+1 ∧ lower.y ≤ p.1.y ∧ p.1.y ≤ lower.y+1 at h
    have b := bounds p hp
    unfold inSnakeSquare x y
    omega
  let adjusted : Nat × Other → Axis → Bool := fun p => old (min step.originalLast p.1,p.2)
  obtain ⟨cover,nearness⟩ := foldLabels_recovers step.chunk x y side insideX insideY adjusted cap
    samples square covers
  have image : samples.map (clippedFoldSample step) =
      (samples.map (foldSample step.chunk)).map (fun p => (min step.originalLast p.1,p.2)) := by
    rw [List.map_map]
    rfl
  constructor
  · intro axis
    constructor
    · obtain ⟨p,hp,value⟩ := (cover axis).1
      exact ⟨(min step.originalLast p.1,p.2),image ▸ List.mem_map_of_mem hp,value⟩
    · obtain ⟨p,hp,value⟩ := (cover axis).2
      exact ⟨(min step.originalLast p.1,p.2),image ▸ List.mem_map_of_mem hp,value⟩
  · rw [image]
    intro a ha
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    refine ⟨min_le_left ..,?_⟩
    intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    have old := nearness p hp q hq
    change min step.originalLast p.1 ≤ min step.originalLast q.1+1
    omega

theorem clippedFold_left (step : FoldStep) (y : Nat) (offCap : snakeCap step.chunk ⟨0,y⟩ = false) :
    min step.originalLast (snakeDecode step.chunk ⟨0,y⟩) = 0 := by
  rw [snakeBoundary_left _ _ offCap,Nat.min_zero]

theorem clippedFold_right (step : FoldStep) (y : Nat) (side : 3 ≤ step.chunk)
    (bound : step.originalLast ≤ 3*step.chunk)
    (offCap : snakeCap step.chunk ⟨step.chunk+2,y⟩ = false) :
    min step.originalLast (snakeDecode step.chunk ⟨step.chunk+2,y⟩) = step.originalLast := by
  rw [snakeBoundary_right _ _ side offCap,Nat.min_eq_left bound]

end TFNP.PlanarPath
