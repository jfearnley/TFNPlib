import TFNP.Reductions.EndOfLineToStrongSperner.SnakeCover

/-! # One fold carries a sign-covering sample back to the old coordinates -/

namespace TFNP.PlanarPath

variable {Other Axis : Type}

def foldLabels (s : Nat) (old : Nat × Other → Axis → Bool)
    (cap : GridPoint × Other → Axis → Bool) (p : GridPoint × Other) : Option Axis → Bool
  | none => snakeDirection s p.1
  | some axis =>
    if snakeCap s p.1 then cap p axis else old (snakeDecode s p.1,p.2) axis

def foldSample (s : Nat) (p : GridPoint × Other) : Nat × Other :=
  (snakeDecode s p.1,p.2)

def signCovering (label : Other → Axis → Bool) (points : List Other) : Prop :=
  ∀ axis : Axis, (∃ p ∈ points, label p axis = true) ∧ (∃ p ∈ points, label p axis = false)

theorem foldLabels_recovers (s x y : Nat) (side : 3 ≤ s) (inX : x < s+2) (inY : y < 7)
    (old : Nat × Other → Axis → Bool) (cap : GridPoint × Other → Axis → Bool)
    (samples : List (GridPoint × Other)) (square : ∀ p ∈ samples, inSnakeSquare x y p.1)
    (covers : signCovering (foldLabels s old cap) samples) :
    signCovering old (samples.map (foldSample s)) ∧
      ∀ p ∈ samples.map (foldSample s), ∀ q ∈ samples.map (foldSample s), p.1 ≤ q.1+1 := by
  let geometry := samples.map Prod.fst
  have covered := covers none
  have valid (v : GridPoint) (present : v ∈ geometry) : inSnakeSquare x y v := by
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp present
    exact square p member
  have extra (b : Bool) (existsSign : ∃ p ∈ samples, foldLabels s old cap p none = b) :
      ∃ v ∈ geometry, snakeDirection s v = b := by
    obtain ⟨p,member,eq⟩ := existsSign
    exact ⟨p.1,List.mem_map_of_mem member,eq⟩
  obtain ⟨avoids,close⟩ := snakeCover_recovers s x y side inX inY geometry valid
    (extra true covered.1) (extra false covered.2)
  have labels (axis : Axis) (b : Bool)
      (existsSign : ∃ p ∈ samples, foldLabels s old cap p (some axis) = b) :
      ∃ v ∈ samples.map (foldSample s), old v axis = b := by
    obtain ⟨p,present,eq⟩ := existsSign
    refine ⟨foldSample s p,List.mem_map_of_mem present,?_⟩
    simpa [foldLabels,foldSample,avoids p.1 (List.mem_map_of_mem present)] using eq
  refine ⟨fun axis => ⟨labels axis true (covers (some axis)).1,labels axis false (covers (some axis)).2⟩,?_⟩
  intro p hp q hq
  obtain ⟨a,pa,rfl⟩ := List.mem_map.mp hp
  obtain ⟨b,pb,rfl⟩ := List.mem_map.mp hq
  exact close a.1 (List.mem_map_of_mem pa) b.1 (List.mem_map_of_mem pb)

end TFNP.PlanarPath
