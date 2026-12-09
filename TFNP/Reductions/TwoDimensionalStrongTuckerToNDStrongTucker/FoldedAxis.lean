import TFNP.Reductions.EndOfLineToStrongSperner.FoldedSample
import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldGeometry

/-! # Lifting a sign-covering sample through all folds on one axis -/

namespace TFNP.PlanarPath

variable {Other Axis : Type}

def decodeSymmetricAxis (steps : List FoldStep) (p : AxisPoint Other) : AxisPoint Other :=
  steps.foldl (fun q step => symmetricFoldSample step (unpackAxis q)) p

def symmetricAxisLabel (old : AxisPoint Other → Axis → Bool) :
    (steps : List FoldStep) → AxisPoint Other → FoldedAxes Axis steps → Bool
  | [], p, axis => old p axis
  | step :: tail, p, axis => symmetricFoldLabels step (symmetricAxisLabel old tail) (unpackAxis p) axis

def reflectFoldedAxis (last : Nat) (reflect : Other → Other) (p : AxisPoint Other) : AxisPoint Other :=
  (last - p.1, p.2.1.map (7 - ·), reflect p.2.2)

def onFoldedBoundary (last : Nat) (boundary : Other → Prop) (p : AxisPoint Other) : Prop :=
  p.1 = 0 ∨ p.1 = last ∨ 0 ∈ p.2.1 ∨ 7 ∈ p.2.1 ∨ boundary p.2.2

private theorem unpackAxis_head (p : AxisPoint Other) : (unpackAxis p).1.y = p.2.1[0]?.getD 0 := by
  rcases p with ⟨x, coordinates, rest⟩
  cases coordinates <;> rfl

theorem symmetricAxisLabel_boundary_recovers (old : AxisPoint Other → Axis → Bool)
    (reflect : Other → Other) (boundary : Other → Prop) {first last : Nat} {steps : List FoldStep}
    (chain : SymmetricFoldChain first last steps)
    (p : AxisPoint Other) (a : FoldedAxes Axis steps) (fits : foldBounds last steps.length p)
    (edge : onFoldedBoundary last boundary p)
    (different : symmetricAxisLabel old steps (reflectFoldedAxis last reflect p) a ≠ !(symmetricAxisLabel old steps p a)) :
    let restored := decodeSymmetricAxis steps p
    foldBounds first 0 restored ∧ onFoldedBoundary first boundary restored ∧
      decodeSymmetricAxis steps (reflectFoldedAxis last reflect p) = reflectFoldedAxis first reflect restored ∧
      ∃ baseAxis, old (reflectFoldedAxis first reflect restored) baseAxis ≠ !(old restored baseAxis) := by
  induction chain generalizing p with
  | initial => exact ⟨fits, edge, rfl, a, different⟩
  | @next n tail large odd previous ih =>
    let s := symmetricFoldChunk n
    have endpoint : symmetricFoldedLast n = s + 2 := by simp [s, symmetricFoldedLast, large.not_ge]
    rcases p with ⟨coordinate, added, rest⟩
    cases added with
    | nil => simp [foldBounds] at fits
    | cons k added =>
      let point : GridPoint := ⟨coordinate, k⟩
      have hx : point.x ≤ s + 2 := endpoint ▸ fits.1
      have hy : point.y ≤ 7 := fits.2.2 k (List.mem_cons_self ..)
      have side := symmetricFoldChunk_side large odd
      change symmetricFoldLabels ⟨n, s⟩ (symmetricAxisLabel old tail)
        (⟨symmetricFoldedLast n - coordinate, 7 - k⟩, added.map (7 - ·), reflect rest) a ≠
        !(symmetricFoldLabels ⟨n, s⟩ (symmetricAxisLabel old tail) (point, added, rest) a) at different
      rw [endpoint] at different
      change symmetricFoldLabels ⟨n, s⟩ (symmetricAxisLabel old tail)
        (snakeReflection s point, added.map (7 - ·), reflect rest) a ≠
        !(symmetricFoldLabels ⟨n, s⟩ (symmetricAxisLabel old tail) (point, added, rest) a) at different
      cases a with
      | none => exact (different (snakeDirection_reflect s point side hx hy)).elim
      | some axis =>
        have cap := snakeCap_reflect s point hx hy
        cases capped : snakeCap s point with
        | true =>
          simp only [symmetricFoldLabels, foldLabels, cap, capped, ↓reduceIte] at different
          exact (different (snakeDirection_reflect s point side hx hy)).elim
        | false =>
          let sample := symmetricFoldSample ⟨n, s⟩ (point, added, rest)
          have reflected : symmetricFoldSample ⟨n, s⟩ (snakeReflection s point, added.map (7 - ·), reflect rest) =
              reflectFoldedAxis n reflect sample :=
            Prod.ext (symmetricFoldSample_reflect large odd point _ _ hx hy) rfl
          simp only [symmetricFoldLabels, foldLabels, cap, capped, Bool.false_eq_true, ↓reduceIte] at different
          change symmetricAxisLabel old tail
              (symmetricFoldSample ⟨n, s⟩ (snakeReflection s point, added.map (7 - ·), reflect rest)) axis ≠
            !(symmetricAxisLabel old tail sample axis) at different
          rw [reflected] at different
          have sampleFits : foldBounds n tail.length sample :=
            ⟨min_le_left .., Nat.succ.inj fits.2.1, fun v member => fits.2.2 v (List.mem_cons_of_mem _ member)⟩
          have sampleEdge : onFoldedBoundary n boundary sample := by
            have decodeEdge (onEdge : point.x = 0 ∨ point.x = s + 2 ∨ point.y = 0 ∨ point.y = 7) :
                onFoldedBoundary n boundary sample := by
              exact (symmetricFoldSample_boundary large odd point (added, rest) capped onEdge).elim Or.inl
                (fun atEnd => Or.inr (Or.inl atEnd))
            rcases edge with left | right | low | high | other
            · exact decodeEdge (Or.inl left)
            · exact decodeEdge (Or.inr (Or.inl (endpoint ▸ right)))
            · rcases List.mem_cons.mp low with head | tailMember
              · exact decodeEdge (Or.inr (Or.inr (Or.inl head.symm)))
              · exact Or.inr (Or.inr (Or.inl tailMember))
            · rcases List.mem_cons.mp high with head | tailMember
              · exact decodeEdge (Or.inr (Or.inr (Or.inr head.symm)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl tailMember)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr other)))
          obtain ⟨bounded, onBoundary, opposite, err⟩ := ih sample axis sampleFits sampleEdge different
          dsimp only
          refine ⟨bounded, onBoundary, ?_, err⟩
          change decodeSymmetricAxis tail
              (symmetricFoldSample ⟨n, s⟩
                (⟨symmetricFoldedLast n - coordinate, 7 - k⟩, added.map (7 - ·), reflect rest)) = _
          rw [endpoint]
          change decodeSymmetricAxis tail
              (symmetricFoldSample ⟨n, s⟩ (snakeReflection s point, added.map (7 - ·), reflect rest)) = _
          rwa [reflected]

theorem symmetricAxisLabel_antipodal (old : AxisPoint Other → Axis → Bool)
    (reflect : Other → Other) (boundary : Other → Prop) {first last : Nat} {steps : List FoldStep}
    (chain : SymmetricFoldChain first last steps)
    (antipodal : ∀ p a, foldBounds first 0 p → onFoldedBoundary first boundary p →
      old (reflectFoldedAxis first reflect p) a = !(old p a))
    (p : AxisPoint Other) (a : FoldedAxes Axis steps) (fits : foldBounds last steps.length p)
    (edge : onFoldedBoundary last boundary p) :
    symmetricAxisLabel old steps (reflectFoldedAxis last reflect p) a = !(symmetricAxisLabel old steps p a) := by
  by_contra different
  obtain ⟨bounded, onBoundary, _, axis, error⟩ :=
    symmetricAxisLabel_boundary_recovers old reflect boundary chain p a fits edge different
  exact error (antipodal _ axis bounded onBoundary)

theorem symmetricAxisLabel_recovers (old : AxisPoint Other → Axis → Bool) {first last : Nat} {steps : List FoldStep}
    (chain : SymmetricFoldChain first last steps) (points : List (AxisPoint Other))
    (bounds : ∀ p ∈ points, foldBounds last steps.length p)
    (near : ∀ p ∈ points, ∀ q ∈ points, foldNear p q)
    (covers : signCovering (symmetricAxisLabel old steps) points) :
    signCovering old (points.map (decodeSymmetricAxis steps)) ∧
      (∀ p ∈ points.map (decodeSymmetricAxis steps), foldBounds first 0 p) ∧
      ∀ p ∈ points.map (decodeSymmetricAxis steps), ∀ q ∈ points.map (decodeSymmetricAxis steps), foldNear p q := by
  induction chain generalizing points with
  | initial =>
    rw [show decodeSymmetricAxis ([] : List FoldStep) = (id : AxisPoint Other → AxisPoint Other) from rfl, List.map_id]
    exact ⟨covers, bounds, near⟩
  | @next n tail large odd previous ih =>
    let step : FoldStep := ⟨n, symmetricFoldChunk n⟩
    let splitPoints := points.map unpackAxis
    let restored := splitPoints.map (symmetricFoldSample step)
    have newLast : symmetricFoldedLast n = step.chunk + 2 := by simp [symmetricFoldedLast, large.not_ge, step]
    have splitBounds (p : GridPoint × (List Nat × Other)) (member : p ∈ splitPoints) :
        p.1.x ≤ step.chunk + 2 ∧ p.1.y ≤ 7 := by
      obtain ⟨⟨coordinate, added, rest⟩, original, rfl⟩ := List.mem_map.mp member
      have info := bounds _ original
      refine ⟨newLast ▸ info.1, ?_⟩
      cases added with
      | nil => exact (by decide : 0 ≤ 7)
      | cons k added => exact info.2.2 k (List.mem_cons_self ..)
    have splitNear (p : GridPoint × (List Nat × Other)) (hp : p ∈ splitPoints)
        (q : GridPoint × (List Nat × Other)) (hq : q ∈ splitPoints) : closeGridPoints p.1 q.1 := by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact ⟨(near a ha b hb).1, (near b hb a ha).1,
        by rw [unpackAxis_head, unpackAxis_head]; exact (near a ha b hb).2 0,
        by rw [unpackAxis_head, unpackAxis_head]; exact (near b hb a ha).2 0⟩
    have splitSigns : signCovering (symmetricFoldLabels step (symmetricAxisLabel old tail)) splitPoints := by
      intro axis
      obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := covers axis
      exact ⟨⟨unpackAxis p, List.mem_map_of_mem hp, yes⟩, unpackAxis q, List.mem_map_of_mem hq, no⟩
    obtain ⟨signs, boundNear⟩ := symmetricFoldLabels_recovers large odd (symmetricAxisLabel old tail)
      splitPoints splitBounds splitNear splitSigns
    change signCovering (symmetricAxisLabel old tail) restored at signs
    have original {p : AxisPoint Other} (hp : p ∈ restored) :
        ∃ q ∈ points, p = symmetricFoldSample step (unpackAxis q) := by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
      exact ⟨q, hq, rfl⟩
    have restoredBounds (p : AxisPoint Other) (hp : p ∈ restored) : foldBounds n tail.length p := by
      have width := (boundNear p hp).1
      obtain ⟨⟨coordinate, added, rest⟩, hq, rfl⟩ := original hp
      obtain ⟨_, count, range⟩ := bounds _ hq
      cases added with
      | nil => simp at count
      | cons k added =>
        exact ⟨width, Nat.succ.inj count, fun b member => range b (List.mem_cons_of_mem _ member)⟩
    have restoredNear (p : AxisPoint Other) (hp : p ∈ restored) (q : AxisPoint Other) (hq : q ∈ restored) : foldNear p q := by
      have head := (boundNear p hp).2 q hq
      obtain ⟨a, ha, rfl⟩ := original hp
      obtain ⟨b, hb, rfl⟩ := original hq
      refine ⟨head, fun i => ?_⟩
      change a.2.1.tail[i]?.getD 0 ≤ b.2.1.tail[i]?.getD 0 + 1
      have lookup (values : List Nat) : values.tail[i]?.getD 0 = values[i+1]?.getD 0 := by cases values <;> rfl
      rw [lookup, lookup]
      exact (near a ha b hb).2 (i+1)
    have recovered := ih restored restoredBounds restoredNear signs
    have flatten : restored.map (decodeSymmetricAxis tail) = points.map (decodeSymmetricAxis (step :: tail)) := by
      simp only [restored, splitPoints, List.map_map]
      rfl
    rwa [flatten] at recovered

end TFNP.PlanarPath
