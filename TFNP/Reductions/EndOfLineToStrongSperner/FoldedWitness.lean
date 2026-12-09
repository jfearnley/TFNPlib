import TFNP.Problems.StrongSperner.Extraction
import TFNP.Reductions.EndOfLineToStrongSperner.PaddedSigns

/-! # Unfold an accepted StrongSperner witness into a planar sample -/

namespace TFNP.PlanarPath

private theorem close_lengths (p q : StrongSperner.Point) (length : p.length = q.length)
    (near : StrongSperner.close p q = true) (i : Nat) :
    (p.map List.length)[i]?.getD 0 ≤ (q.map List.length)[i]?.getD 0+1 := by
  by_cases inside : i < p.length
  · have other : i < q.length := length ▸ inside
    have zipped : i < (p.zip q).length := by simpa only [List.length_zip,length,min_self] using other
    have test := List.all_eq_true.mp near ((p.zip q)[i]'zipped) (List.getElem_mem ..)
    simp only [List.getElem_zip,Bool.and_eq_true,decide_eq_true_eq] at test
    simpa only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_eq_getElem other,
      Option.map_some,Option.getD_some] using test.1
  · have other : q.length ≤ i := by omega
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none other]
    exact Nat.zero_le _

theorem foldedWitness_unfolds (x : EndOfLine.Instance) (g : StrongSperner.Instance) (ps : List StrongSperner.Point)
    (side : g.side.length = 8)
    (width : let d := (axisFoldSchedule (refinementSide x)).2.length; g.axes.length = d+d+2)
    (signs : ∀ p ∈ ps, g.signs p = foldedPathLabel (x,p.map List.length))
    (accepted : StrongSperner.IsSolution g (.points ps)) :
    let samples := ps.map (fun p => restorePlanarPoint (x,p.map List.length))
    signCovering (fun p axis => refinedPathSign (x,p,axis)) samples ∧
      (∀ p ∈ samples, p.x ≤ refinementSide x ∧ p.y ≤ refinementSide x) ∧
      ∀ p ∈ samples, ∀ q ∈ samples, closeGridPoints p q := by
  let schedule := axisFoldSchedule (refinementSide x)
  let steps := schedule.2
  let d := steps.length
  let read (p : StrongSperner.Point) := readFoldedPoint schedule.1 d (p.map List.length)
  let axes := axisOrder (axisOrder planarAxes steps) steps
  let points := ps.map read
  change g.axes.length = d+d+2 at width
  simp only [StrongSperner.IsSolution,StrongSperner.check,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq] at accepted
  have valid (p : StrongSperner.Point) (hp : p ∈ ps) : p.length = g.axes.length ∧ ∀ c ∈ p, c.length < 8 := by
    have check := accepted.1.1.2 p hp
    simpa only [StrongSperner.Instance.validPoint,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
      decide_eq_true_eq,side] using check
  have plen (p : StrongSperner.Point) (hp : p ∈ ps) : d+d ≤ (p.map List.length).length := by
    rw [List.length_map,(valid p hp).1,width]
    omega
  have pointBound (p : StrongSperner.Point) (hp : p ∈ ps) :=
    readFoldedPoint_bounds schedule.1 d (p.map List.length) (plen p hp) (fun c hc => by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
      exact Nat.le_of_lt_succ ((valid p hp).2 q hq))
  have pointNear (p : StrongSperner.Point) (hp : p ∈ ps) (q : StrongSperner.Point) (hq : q ∈ ps) :=
    readFoldedPoint_near schedule.1 d (p.map List.length) (q.map List.length)
      (close_lengths p q ((valid p hp).1.trans (valid q hq).1.symm) (accepted.1.2 p hp q hq))
  have lookup (p : StrongSperner.Point) (hp : p ∈ ps) :
      g.signs p = axes.map (foldedPathSign x steps (read p)) :=
    (signs p hp).trans (foldedPathLabel_read x _ (plen p hp))
  have axisCount : axes.length = g.axes.length := by
    rw [width]
    simp only [axes, axisOrder_length, planarAxes, List.length_cons, List.length_nil, d, Nat.add_assoc]
  have spread := (StrongSperner.covers_iff g ps).mp accepted.2
  have covers : signCovering (foldedPathSign x steps) points := by
    intro a
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp (axisOrder_complete (axisOrder planarAxes steps)
      (fun b => axisOrder_complete planarAxes (by intro b; cases b <;> simp [planarAxes]) steps b) steps a)
    have witness (b : Bool) (seen : ∃ p ∈ ps, (g.signs p)[i]?.getD false = b) :
        ∃ p ∈ points, foldedPathSign x steps p a = b := by
      obtain ⟨p,hp,sign⟩ := seen
      refine ⟨read p,List.mem_map_of_mem hp,?_⟩
      rw [lookup p hp,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,eq] at sign
      exact sign
    have seen := spread i (axisCount ▸ hi)
    exact ⟨witness true seen.1,witness false seen.2⟩
  have xBounds (p : AxisPoint (Nat × List Nat)) (hp : p ∈ points) :
      foldBounds schedule.1 d (swapCoordinates p) := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (pointBound q hq).2
  have yBounds (p : AxisPoint (Nat × List Nat)) (hp : p ∈ points) : foldBounds schedule.1 d p := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (pointBound q hq).1
  have xNear (p : AxisPoint (Nat × List Nat)) (hp : p ∈ points) (q : AxisPoint (Nat × List Nat)) (hq : q ∈ points) :
      foldNear (swapCoordinates p) (swapCoordinates q) := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact (pointNear a ha b hb).2
  have yNear (p : AxisPoint (Nat × List Nat)) (hp : p ∈ points) (q : AxisPoint (Nat × List Nat)) (hq : q ∈ points) :
      foldNear p q := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
    exact (pointNear a ha b hb).1
  have result := foldedPathSign_recovers x (refinementSide x) schedule.1 steps
    (axisFoldSchedule_chain _) points yBounds xBounds yNear xNear covers
  have image : points.map (projectFolds steps) = ps.map (fun p => restorePlanarPoint (x,p.map List.length)) := by
    rw [show points = ps.map read from rfl,List.map_map]
    apply List.map_congr_left
    intro p _
    exact (restorePlanarPoint_read x (p.map List.length)).symm
  simpa only [image] using result

/-- Recovery computes a specific trichromatic square from the accepted
witness using only its points and the source instance. -/
theorem foldedWitness_coarseCell (x : EndOfLine.Instance) (g : StrongSperner.Instance) (ps : List StrongSperner.Point)
    (side : g.side.length = 8)
    (width : let d := (axisFoldSchedule (refinementSide x)).2.length; g.axes.length = d+d+2)
    (eval : ∀ p, g.validPoint p = true →
      g.labeling.eval (p.flatMap g.thermometer) = foldedPathLabel (x,p.map List.length))
    (accepted : StrongSperner.IsSolution g (.points ps)) :
    let samples := ps.map (fun p => restorePlanarPoint (x,p.map List.length))
    let b := coarseCell x samples
    b.x < planarSide x ∧ b.y < planarSide x ∧
      ∀ c : BrouwerColor, c ∈ [scaledPathColor (x,b),scaledPathColor (x,⟨b.x+1,b.y⟩),
        scaledPathColor (x,⟨b.x,b.y+1⟩),scaledPathColor (x,⟨b.x+1,b.y+1⟩)] := by
  have valid : ∀ p ∈ ps, g.validPoint p = true := by
    have h := accepted
    simp only [StrongSperner.IsSolution,StrongSperner.check,Bool.and_eq_true,List.all_eq_true,
      decide_eq_true_eq] at h
    exact h.1.1.2
  obtain ⟨covers,bounds,near⟩ := foldedWitness_unfolds x g ps side width
    (fun p hp => paddedSigns_agree x g p side width (valid p hp) (eval p (valid p hp))) accepted
  exact refinedPathSign_coarseCell x _ bounds near covers

end TFNP.PlanarPath
