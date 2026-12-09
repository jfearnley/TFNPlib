import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircasePorts

/-! # The staircase fits in a finite box with a background margin -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

private theorem unsigned_bound (bits : Bits) (initial : Nat) :
    bits.foldl LocalOpt.unsignedStep initial < (initial+1)*2^bits.length := by
  induction bits generalizing initial with
  | nil => simp
  | cons b rest ih =>
    have cap : LocalOpt.unsignedStep initial b+1 ≤ (initial+1)*2 := by
      cases b <;> simp [LocalOpt.unsignedStep] <;> omega
    simp only [List.length_cons,List.foldl_cons,Nat.pow_succ]
    calc
      _ < (LocalOpt.unsignedStep initial b+1)*2^rest.length := ih _
      _ ≤ ((initial+1)*2)*2^rest.length := Nat.mul_le_mul_right _ cap
      _ = _ := by ring

theorem potentialValue_bound (x : EndOfPotentialLine.Instance) (bits : Bits) :
    x.value bits < 2^x.potential.outputWidth := by
  have h := unsigned_bound (x.potential.eval bits) 0
  simpa only [EndOfPotentialLine.Instance.value,Nat.zero_add,one_mul,BooleanCircuit.eval_length] using h

private theorem meteredEdge_rankBound {α : Type} (g : PotentialGraph α) (cap : Nat)
    (bounded : ∀ a, g.potential a < cap) (a b : Vertex α) (edge : directionNext g a = some b) :
    newPotential g b < cap := by
  cases a with
  | original tail =>
    cases h : g.next tail with
    | none => simp [directionNext,h] at edge
    | some head =>
      have gains := g.increase tail head h
      have high := bounded head
      simp only [directionNext,h,Option.map_some,Option.some.injEq] at edge
      rw [← edge]
      split
      · exact high
      · change g.potential tail+1 < cap
        omega
  | between tail tick =>
    cases h : g.next tail with
    | none => simp [directionNext,h] at edge
    | some head =>
      have high := bounded head
      simp only [directionNext,h,Option.bind_some] at edge
      split at edge
      · obtain ⟨_,validTick⟩ := ‹g.potential tail < tick ∧ tick < g.potential head›
        rw [← Option.some.inj edge]
        split
        · exact high
        · change tick+1 < cap
          omega
      · contradiction

def staircaseAddressLimit (x : EndOfPotentialLine.Instance) : Nat :=
  meteredStride x * 2^x.potential.outputWidth

def staircaseSide (x : EndOfPotentialLine.Instance) : Nat := 32*staircaseAddressLimit x+16

theorem staircaseSide_pos (x : EndOfPotentialLine.Instance) : 0 < staircaseSide x := by
  unfold staircaseSide
  omega

theorem wireAddress_edgeBound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : MeteredVertex x)
    (edge : (meteredWireGraph x valid).next a = some b) :
    wireAddress x a < staircaseAddressLimit x ∧ wireAddress x b < staircaseAddressLimit x := by
  have projected := congrArg (Option.map Subtype.val) edge
  rw [meteredWireGraph_next x valid a,Option.map_some] at projected
  have rank := meteredEdge_rankBound (increasingGraph x) (2^x.potential.outputWidth)
    (potentialValue_bound x) a.val b.val projected
  have small := meteredSlot_fits x b.val b.property
  let stride := meteredStride x
  let level := (meteredGraph x).potential b.val
  have limit : stride*(level+1) ≤ staircaseAddressLimit x :=
    Nat.mul_le_mul_left stride rank
  have bound : wireAddress x b < staircaseAddressLimit x := by
    have below : stride*level+meteredSlot b.val < stride*level+stride :=
      Nat.add_lt_add_left small _
    rw [← Nat.mul_succ] at below
    exact below.trans_le limit
  exact ⟨(wireAddress_increases x valid a b edge).trans bound,bound⟩

private theorem eastBound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Nat)
    (track : staircaseEast x ⟨a,b⟩ = true) :
    a < staircaseAddressLimit x ∧ b < staircaseAddressLimit x := by
  obtain ⟨tail,head,edge,row,lo,hi⟩ := (staircaseEast_correct x valid _).mp track
  have bounded := wireAddress_edgeBound x valid tail head edge
  change b = wireAddress x tail at row
  exact ⟨hi.trans bounded.2,row ▸ bounded.1⟩

private theorem westBound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Nat)
    (track : staircaseWest x ⟨a,b⟩ = true) :
    a < staircaseAddressLimit x ∧ b < staircaseAddressLimit x := by
  obtain ⟨tail,head,edge,row,lo,hi⟩ := (staircaseWest_correct x valid _).mp track
  have bounded := wireAddress_edgeBound x valid tail head edge
  change b = wireAddress x tail at row
  exact ⟨hi.trans_lt bounded.2,row ▸ bounded.1⟩

private theorem northBound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Nat)
    (track : staircaseNorth x ⟨a,b⟩ = true) :
    a < staircaseAddressLimit x ∧ b < staircaseAddressLimit x := by
  obtain ⟨tail,head,edge,col,lo,hi⟩ := (staircaseNorth_correct x valid _).mp track
  have bounded := wireAddress_edgeBound x valid tail head edge
  change a = wireAddress x head at col
  exact ⟨col ▸ bounded.2,hi.trans bounded.2⟩

private theorem southBound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : Nat)
    (track : staircaseSouth x ⟨a,b⟩ = true) :
    a < staircaseAddressLimit x ∧ b < staircaseAddressLimit x := by
  obtain ⟨tail,head,edge,col,lo,hi⟩ := (staircaseSouth_correct x valid _).mp track
  have bounded := wireAddress_edgeBound x valid tail head edge
  change a = wireAddress x head at col
  exact ⟨col ▸ bounded.2,hi.trans_lt bounded.2⟩

private theorem widenedTrack_bound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (s t : Nat)
    (track : widenedTrack x ⟨s,t⟩ = true) :
    s < 32*staircaseAddressLimit x ∧ t < 32*staircaseAddressLimit x := by
  change ((t%32 == 0 && (staircaseEast x ⟨s/32,t/32⟩ ||
      (s%32 == 0 && 0 < s/32 && staircaseEast x ⟨s/32-1,t/32⟩))) ||
    (s%32 == 0 && (staircaseNorth x ⟨s/32,t/32⟩ ||
      (t%32 == 0 && 0 < t/32 && staircaseNorth x ⟨s/32,t/32-1⟩)))) = true at track
  · have arms : staircaseEast x ⟨s/32,t/32⟩ = true ∨ staircaseWest x ⟨s/32,t/32⟩ = true ∨
        staircaseNorth x ⟨s/32,t/32⟩ = true ∨ staircaseSouth x ⟨s/32,t/32⟩ = true := by
        simp only [Bool.and_eq_true_iff,Bool.or_eq_true] at track
        rcases track with ⟨_,(e | ⟨⟨_,p⟩,w⟩)⟩ | ⟨_,(n | ⟨⟨_,p⟩,z⟩)⟩
        · exact Or.inl e
        · exact Or.inr (Or.inl (Bool.and_eq_true_iff.mpr ⟨p,w⟩))
        · exact Or.inr (Or.inr (Or.inl n))
        · exact Or.inr (Or.inr (Or.inr (Bool.and_eq_true_iff.mpr ⟨p,z⟩)))
    have box : s/32 < staircaseAddressLimit x ∧ t/32 < staircaseAddressLimit x := by
      rcases arms with e | w | n | z
      · exact eastBound x valid _ _ e
      · exact westBound x valid _ _ w
      · exact northBound x valid _ _ n
      · exact southBound x valid _ _ z
    omega

private theorem widenedCrossing_bound (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (s t : Nat)
    (track : widenedCrossing x ⟨s,t⟩ = true) :
    s < 32*staircaseAddressLimit x ∧ t < 32*staircaseAddressLimit x := by
  unfold widenedCrossing at track
  dsimp only at track
  split at track
  · rename_i hit
    have parts := Bool.and_eq_true_iff.mp hit
    have coords := Bool.and_eq_true_iff.mp parts.1
    have center := eastBound x valid _ _ (Bool.and_eq_true_iff.mp parts.2).1
    have sNear := abs_le.mp (of_decide_eq_true coords.1)
    have tNear := abs_le.mp (of_decide_eq_true coords.2)
    dsimp only [routeScale,crossingRadius] at center sNear tNear
    omega
  · exact widenedTrack_bound x valid s t track

theorem staircasePicture_far (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : ℤ)
    (far : 32*(staircaseAddressLimit x : ℤ) ≤ a ∨ 32*(staircaseAddressLimit x : ℤ) ≤ b)
    (nonnegX : 0 ≤ a) : staircasePicture x (a,b) = false := by
  by_cases nonnegY : 0 ≤ b
  · simp only [staircasePicture,not_lt_of_ge nonnegX,not_lt_of_ge nonnegY,↓reduceIte]
    apply Bool.eq_false_iff.mpr
    intro track
    have bounded := widenedCrossing_bound x valid _ _ track
    omega
  · simp [staircasePicture,nonnegX,not_le.mp nonnegY]

end TFNP.MeteredSubdivision
