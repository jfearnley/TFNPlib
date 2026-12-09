import TFNP.Reductions.EndOfLineToStrongSperner.AxisPlan

/-! # Recover a sign-covering sample through a whole fold schedule -/

namespace TFNP.PlanarPath

abbrev AxisPoint (Other : Type) := Nat × List Nat × Other

def FoldedAxes (Axis : Type) : List FoldStep → Type
  | [] => Axis
  | _ :: tail => Option (FoldedAxes Axis tail)

variable {Other Axis : Type}

def unpackAxis (p : AxisPoint Other) : GridPoint × (List Nat × Other) :=
  (⟨p.1,p.2.1.headD 0⟩,p.2.1.tail,p.2.2)

def decodeAxis (steps : List FoldStep) (p : AxisPoint Other) : AxisPoint Other :=
  steps.foldl (fun q step => clippedFoldSample step (unpackAxis q)) p

def FoldCap (Other Axis : Type) := (tail : List FoldStep) → GridPoint × (List Nat × Other) → FoldedAxes Axis tail → Bool

def foldedAxisLabel (old : AxisPoint Other → Axis → Bool) (cap : FoldCap Other Axis) :
    (steps : List FoldStep) → AxisPoint Other → FoldedAxes Axis steps → Bool
  | [],p,a => old p a
  | step :: tail,p,a => clippedFoldLabels step (foldedAxisLabel old cap tail) (cap tail) (unpackAxis p) a

def foldBounds (last axes : Nat) (p : AxisPoint Other) : Prop :=
  p.1 ≤ last ∧ p.2.1.length = axes ∧ (∀ k ∈ p.2.1, k ≤ 7)

def foldNear (p q : AxisPoint Other) : Prop :=
  p.1 ≤ q.1+1 ∧ ∀ i : Nat, p.2.1[i]?.getD 0 ≤ q.2.1[i]?.getD 0+1

private theorem tail_lookup (l : List Nat) (i : Nat) : l.tail[i]?.getD 0 = l[i+1]?.getD 0 := by
  cases l <;> rfl

private theorem sample_head (p : AxisPoint Other) : (unpackAxis p).1.y = p.2.1[0]?.getD 0 := by
  rcases p with ⟨x,l,rest⟩
  cases l <;> rfl

private theorem tail_member (l : List Nat) {k : Nat} (member : k ∈ l.tail) : k ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l => exact List.mem_cons_of_mem a member

theorem decodeAxis_payload (steps : List FoldStep) (p : AxisPoint Other) : (decodeAxis steps p).2.2 = p.2.2 := by
  induction steps generalizing p with
  | nil => rfl
  | cons step tail ih => exact ih (clippedFoldSample step (unpackAxis p))

theorem foldSchedule_recovers (old : AxisPoint Other → Axis → Bool) (cap : FoldCap Other Axis)
    (first last : Nat) (steps : List FoldStep) (chain : FoldChain first last steps)
    (points : List (AxisPoint Other))
    (bounds : ∀ p ∈ points, foldBounds first steps.length p)
    (near : ∀ p ∈ points, ∀ q ∈ points, foldNear p q)
    (covers : signCovering (foldedAxisLabel old cap steps) points) :
    signCovering old (points.map (decodeAxis steps)) ∧
      (∀ p ∈ points.map (decodeAxis steps), foldBounds last 0 p) ∧
      ∀ p ∈ points.map (decodeAxis steps), ∀ q ∈ points.map (decodeAxis steps), foldNear p q := by
  induction steps generalizing first points with
  | nil =>
    change first = last at chain
    subst first
    rw [show decodeAxis ([] : List FoldStep) = (id : AxisPoint Other → AxisPoint Other) from rfl,List.map_id]
    exact ⟨covers,bounds,near⟩
  | cons step tail ih =>
    obtain ⟨rfl,chunk,_,remaining⟩ : first = step.chunk+2 ∧ 3 ≤ step.chunk ∧ step.originalLast ≤ 3*step.chunk ∧
      FoldChain step.originalLast last tail := chain
    let splitPoints := points.map unpackAxis
    let restored := splitPoints.map (clippedFoldSample step)
    have splitBounds (p : GridPoint × (List Nat × Other)) (h : p ∈ splitPoints) :
        p.1.x ≤ step.chunk+2 ∧ p.1.y ≤ 7 := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      have info := bounds q hq
      refine ⟨info.1,?_⟩
      rcases q with ⟨c,ls,rest⟩
      cases ls with
      | nil => change 0 ≤ 7; decide
      | cons i is => exact info.2.2 i (List.mem_cons_self ..)
    have splitNear (p : GridPoint × (List Nat × Other)) (hp : p ∈ splitPoints)
        (q : GridPoint × (List Nat × Other)) (hq : q ∈ splitPoints) : closeGridPoints p.1 q.1 := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      exact ⟨(near a ha b hb).1,(near b hb a ha).1,
        by rw [sample_head,sample_head]; exact (near a ha b hb).2 0,
        by rw [sample_head,sample_head]; exact (near b hb a ha).2 0⟩
    have splitSigns : signCovering (clippedFoldLabels step (foldedAxisLabel old cap tail) (cap tail)) splitPoints := by
      intro axis
      obtain ⟨⟨p,hp,yes⟩,⟨q,hq,no⟩⟩ := covers axis
      exact ⟨⟨unpackAxis p,List.mem_map_of_mem hp,yes⟩,⟨unpackAxis q,List.mem_map_of_mem hq,no⟩⟩
    obtain ⟨signs,boundNear⟩ := clippedFold_recovers step chunk (foldedAxisLabel old cap tail)
      (cap tail) splitPoints splitBounds splitNear splitSigns
    have original {p : AxisPoint Other} (hp : p ∈ restored) :
        ∃ q ∈ points, p = clippedFoldSample step (unpackAxis q) := by
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
      exact ⟨q,hq,rfl⟩
    have restoredBounds (p : AxisPoint Other) (hp : p ∈ restored) : foldBounds step.originalLast tail.length p := by
      have width := (boundNear p hp).1
      obtain ⟨q,hq,rfl⟩ := original hp
      obtain ⟨_,len,range⟩ := bounds q hq
      exact ⟨width,by simp only [clippedFoldSample,unpackAxis,List.length_tail]; simp at len; omega,
        fun k member => range k (tail_member _ member)⟩
    have restoredNear (p : AxisPoint Other) (hp : p ∈ restored) (q : AxisPoint Other) (hq : q ∈ restored) : foldNear p q := by
      have head := (boundNear p hp).2 q hq
      obtain ⟨a,ha,rfl⟩ := original hp
      obtain ⟨b,hb,rfl⟩ := original hq
      refine ⟨head,fun i => ?_⟩
      change a.2.1.tail[i]?.getD 0 ≤ b.2.1.tail[i]?.getD 0+1
      rw [tail_lookup,tail_lookup]
      exact (near a ha b hb).2 (i+1)
    have recovered := ih _ remaining restored restoredBounds restoredNear signs
    have flatten : restored.map (decodeAxis tail) = points.map (decodeAxis (step::tail)) := by
      simp only [restored,splitPoints,List.map_map]
      rfl
    rwa [flatten] at recovered

end TFNP.PlanarPath
