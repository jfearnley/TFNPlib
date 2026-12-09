import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.DagNetwork
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.MirroredPaths

/-!
# A ranked path network whose endpoints solve the DAG or the matching

Compose the compression gadgets with the mirrored-path construction. The
same partial matching can serve both gadgets, since an unmatched port in
either gadget yields a witness for that matching.
-/

namespace TFNP.PathCompression

open MeteredSubdivision

abbrev NetworkNode (holes size : Nat) := MirroredPaths.Node holes (DagPoint size)

def dagGraph {size holes : Nat} (d : Dag size) (m : Matching holes) : PotentialGraph (DagPoint size) where
  next := dagSuccessor d m
  prev := dagPredecessor d m
  potential := dagPotential (holes := holes) d
  inv p q := ⟨dagSuccessor_predecessor d m p q,dagPredecessor_successor d m p q⟩
  increase := dagPotential_increases d m

def rootPoint {size : Nat} (seed : Fin size) : DagPoint size := ⟨seed,0,0⟩

theorem blockedRoot_recovers {size holes : Nat} (d : Dag size) (m : Matching holes) (seed : Fin size)
    (positive : 0 < holes) (blocked : (dagGraph d m).next (rootPoint seed) = none) :
    d.next seed = none ∨ ∃ i, m.next i = none := by
  apply forwardBlocks_recover d m (rootPoint seed) _ blocked
  change 0 ≤ dagLength holes size ∧ 0 < holes+(dagLength holes size-0)
  omega

def combinedNetwork {size holes : Nat} (d : Dag size) (m : Matching holes) (seed : Fin size)
    (seedZero : seed.val = 0) (seedOutgoing : ((dagGraph d m).next (rootPoint seed)).isSome = true)
    (cap : Nat) (bounded : ∀ a, d.rank a ≤ cap) : PotentialGraph (NetworkNode holes size) :=
  MirroredPaths.build (dagGraph d m) m (rootPoint seed) (dagRoot_predecessor d m seed seedZero) seedOutgoing
    (cap*(dagLength holes size+1)+dagLength holes size) (dagPotential_bound d cap bounded)

theorem combinedNetwork_start {size holes : Nat} (d : Dag size) (m : Matching holes) (seed : Fin size)
    (seedZero : seed.val = 0) (seedOutgoing : ((dagGraph d m).next (rootPoint seed)).isSome = true)
    (cap : Nat) (bounded : ∀ a, d.rank a ≤ cap) (wired : (m.next (Fin.last holes)).isSome = true) :
    let g := combinedNetwork d m seed seedZero seedOutgoing cap bounded
    g.prev .start = none ∧ (g.next .start).isSome = true ∧ g.potential .start = 0 :=
  MirroredPaths.start_ready (dagGraph d m) m (rootPoint seed)
    (cap*(dagLength holes size+1)+dagLength holes size) wired

theorem combinedNetwork_endpoint {size holes : Nat} (d : Dag size) (m : Matching holes) (seed : Fin size)
    (seedZero : seed.val = 0) (seedOutgoing : ((dagGraph d m).next (rootPoint seed)).isSome = true)
    (cap : Nat) (bounded : ∀ a, d.rank a ≤ cap) (v : NetworkNode holes size)
    (other : v ≠ .start)
    (endpoint : let g := combinedNetwork d m seed seedZero seedOutgoing cap bounded; (g.next v).isSome ≠ (g.prev v).isSome) :
    (∃ p q, d.next p = some q ∧ d.next q = none) ∨ (∃ i, m.next i = none) ∨ (∃ j, m.prev j = none) := by
  rcases MirroredPaths.endpoint (dagGraph d m) m (rootPoint seed) v other endpoint with sink | failedForward | failedBackward
  · obtain ⟨q,incoming,terminal⟩ := sink
    cases pred : dagPredecessor d m q with
    | none =>
      have contradiction : (none : Option (DagPoint size)).isSome = true := pred ▸ incoming
      cases contradiction
    | some p =>
      have edge := dagPredecessor_successor d m p q pred
      rcases dagSink_recovery d m p q edge terminal with found | missing
      · exact Or.inl ⟨p.owner,q.owner,found⟩
      · exact Or.inr (Or.inl missing)
  · exact Or.inr (Or.inl failedForward)
  · exact Or.inr (Or.inr failedBackward)

end TFNP.PathCompression
