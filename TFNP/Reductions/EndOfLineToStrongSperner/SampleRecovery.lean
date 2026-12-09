import TFNP.Reductions.EndOfLineToStrongSperner.FoldedWitness
import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRecovery

/-! # One restored witness point locates three candidate EndOfLine vertices

A covering fine-grid sample determines a coarse square containing every
sample point. Its endpoint lies in a chart of one of the square's four
corners. The height of any sample point therefore locates the endpoint
within three candidate indices. Recovery checks those indices directly.
-/

namespace TFNP.PlanarPath

open EndOfLineToLeaf (inverseAt)

def nearbyLineIndices (p : GridPoint) : List Nat :=
  let index := colorAddress (p.y/16)/6
  [index-1,index,index+1]

def nearbyIndexCheck (input : EndOfLine.Instance × Nat) : Bool :=
  let (x,index) := input
  EndOfLine.check (x,.vertex (bitsAt x index))

def recoverNearbyLine (input : EndOfLine.Instance × GridPoint) : EndOfLine.Answer :=
  let (x,p) := input
  if !x.valid then .invalidInstance
  else if !inverseAt x x.zero then .vertex x.zero
  else
    match (nearbyLineIndices p).find? (fun i => nearbyIndexCheck (x,i)) with
    | some i => .vertex (bitsAt x i)
    | none => .vertex x.zero

private theorem find_nearby_index (x : EndOfLine.Instance) (valid : x.valid = true)
    (inverse : inverseAt x x.zero = true) (p : GridPoint) (i : Nat)
    (listed : i ∈ nearbyLineIndices p) (solution : EndOfLine.IsSolution x (.vertex (bitsAt x i))) :
    EndOfLine.IsSolution x (recoverNearbyLine (x,p)) := by
  cases hit : (nearbyLineIndices p).find? (fun i => nearbyIndexCheck (x,i)) with
  | none =>
    have missed := List.find?_eq_none.mp hit i listed
    exact (missed (show nearbyIndexCheck (x,i) = true from solution)).elim
  | some j =>
    have found := List.find?_some hit
    have accepted : EndOfLine.IsSolution x (.vertex (bitsAt x j)) := found
    simpa [recoverNearbyLine,valid,inverse,hit] using accepted

theorem recoverNearbyLine_correct (x : EndOfLine.Instance) (points : List GridPoint) (p : GridPoint) (sample : p ∈ points)
    (bounds : ∀ q ∈ points, q.x ≤ refinementSide x ∧ q.y ≤ refinementSide x)
    (near : ∀ q ∈ points, ∀ r ∈ points, closeGridPoints q r)
    (covers : signCovering (fun q axis => refinedPathSign (x,q,axis)) points) :
    EndOfLine.IsSolution x (recoverNearbyLine (x,p)) := by
  cases valid : x.valid
  · simp [recoverNearbyLine,valid,EndOfLine.IsSolution,EndOfLine.check]
  · cases inverse : inverseAt x x.zero
    · simpa [recoverNearbyLine,valid,inverse] using EndOfLine.zero_of_failed_inverse x valid inverse
    · let cell := coarseCell x points
      obtain ⟨xHigh,yHigh,allColors⟩ := refinedPathSign_coarseCell x points bounds near covers
      have colors : touchesAllColors (squareColors x cell) := ⟨allColors .east,allColors .north,allColors .negative⟩
      obtain ⟨corner,inSquare,degree⟩ := square_has_colorEndpoint x valid inverse cell xHigh yHigh colors
      have accepted := (colorEndpoint_recovers x valid inverse (colorVertex corner) degree).2
      apply find_nearby_index x valid inverse p _ _ accepted
      have height := cellLower_fits points (by rintro rfl; cases sample) near p sample
      have heightBounds := (bounds p sample).2
      let y := (cellLower points).y
      let last := planarSide x-1
      have lastEq : last+1 = planarSide x := by have h := wideSide x; unfold last; omega
      have fits : cell.y ≤ p.y/16 ∧ p.y/16 ≤ cell.y+1 := by
        change min (y/16) last ≤ p.y/16 ∧ p.y/16 ≤ min (y/16) last+1
        have vertical := height.2.2
        change y ≤ p.y ∧ p.y ≤ y+1 at vertical
        unfold refinementSide at heightBounds
        omega
      have cornerY : cell.y ≤ corner.y ∧ corner.y ≤ cell.y+1 := by
        simp only [squareCorners,List.mem_cons,List.not_mem_nil,or_false] at inSquare
        rcases inSquare with rfl | rfl | rfl | rfl <;>
          first | exact ⟨le_rfl,Nat.le_succ _⟩ | exact ⟨Nat.le_succ _,le_rfl⟩
      let original := colorAddress (p.y/16)/6
      let actual := (colorVertex corner).y/6
      have difference : original ≤ actual+1 ∧ actual ≤ original+1 := by
        have separation : p.y/16 ≤ corner.y+1 ∧ corner.y ≤ p.y/16+1 := by omega
        unfold original actual colorVertex colorAddress
        dsimp only
        omega
      have listed : actual = original-1 ∨ actual = original ∨ actual = original+1 := by omega
      simpa only [nearbyLineIndices,original,actual,List.mem_cons,List.not_mem_nil,or_false] using listed

def firstFoldedCoordinates (answer : StrongSperner.Answer) : List Nat :=
  match answer with
  | .invalidInstance => []
  | .points points => (points.headD []).map List.length

def recoverFoldedLine (input : EndOfLine.Instance × StrongSperner.Answer) : EndOfLine.Answer :=
  recoverNearbyLine (input.1,restorePlanarPoint (input.1,firstFoldedCoordinates input.2))

theorem recoverFoldedLine_correct (x : EndOfLine.Instance) (g : StrongSperner.Instance) (answer : StrongSperner.Answer)
    (valid : g.valid = true) (side : g.side.length = 8)
    (width : let d := (axisFoldSchedule (refinementSide x)).2.length; g.axes.length = d+d+2)
    (eval : ∀ p, g.validPoint p = true →
      g.labeling.eval (p.flatMap g.thermometer) = foldedPathLabel (x,p.map List.length))
    (accepted : StrongSperner.IsSolution g answer) : EndOfLine.IsSolution x (recoverFoldedLine (x,answer)) := by
  cases answer with
  | invalidInstance => simp [StrongSperner.IsSolution,StrongSperner.check,valid] at accepted
  | points points =>
    have localPoints : ∀ p ∈ points, g.validPoint p = true := by
      have h := accepted
      simp only [StrongSperner.IsSolution,StrongSperner.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      exact h.1.1.2
    obtain ⟨covers,bounds,near⟩ := foldedWitness_unfolds x g points side width (fun p member =>
      paddedSigns_agree x g p side width (localPoints p member) (eval p (localPoints p member))) accepted
    cases points with
    | nil =>
      obtain ⟨q,impossible,_⟩ := (covers false).1
      contradiction
    | cons head rest =>
      let p := restorePlanarPoint (x,head.map List.length)
      have sample : p ∈ (head::rest).map (fun q => restorePlanarPoint (x,q.map List.length)) :=
        List.mem_map_of_mem (List.mem_cons_self ..)
      exact recoverNearbyLine_correct x _ p sample bounds near covers

end TFNP.PlanarPath
