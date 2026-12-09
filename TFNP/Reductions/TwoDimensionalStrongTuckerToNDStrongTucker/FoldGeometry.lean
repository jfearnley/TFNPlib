import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.FoldSchedule

/-! # One symmetric fold preserves antipodality and lifts covering samples -/

namespace TFNP.PlanarPath

variable {Other Axis : Type}

def paddedSample (last : Nat) (p : Nat × Other) : Nat × Other :=
  (symmetricPad last (symmetricFoldMargin last) p.1, p.2)

def symmetricFoldSample (step : FoldStep) (p : GridPoint × Other) : Nat × Other :=
  paddedSample step.originalLast (foldSample step.chunk p)

def symmetricFoldLabels (step : FoldStep) (old : Nat × Other → Axis → Bool)
    (p : GridPoint × Other) : Option Axis → Bool :=
  foldLabels step.chunk (fun q => old (paddedSample step.originalLast q))
    (fun q _ => snakeDirection step.chunk q.1) p

theorem symmetricFoldSample_reflect {last : Nat} (large : 7 < last) (odd : last % 2 = 1)
    (p : GridPoint) (rest reflected : Other) (hx : p.x ≤ symmetricFoldChunk last + 2) (hy : p.y ≤ 7) :
    (symmetricFoldSample ⟨last, symmetricFoldChunk last⟩
      (snakeReflection (symmetricFoldChunk last) p, reflected)).1 =
        last - (symmetricFoldSample ⟨last, symmetricFoldChunk last⟩ (p, rest)).1 := by
  have sum := snakeDecode_reflect _ p (symmetricFoldChunk_side large odd) hx hy
  have decode : snakeDecode (symmetricFoldChunk last) (snakeReflection (symmetricFoldChunk last) p) =
      last + 2 * symmetricFoldMargin last - snakeDecode (symmetricFoldChunk last) p := by
    rw [← symmetricFoldChunk_exact]
    omega
  simp only [symmetricFoldSample, paddedSample, foldSample, decode]
  have law := symmetricPad_reflect last (symmetricFoldMargin last) (snakeDecode (symmetricFoldChunk last) p)
  omega

theorem symmetricFoldSample_boundary {last : Nat} (large : 7 < last) (odd : last % 2 = 1)
    (p : GridPoint) (rest : Other) (offCap : snakeCap (symmetricFoldChunk last) p = false)
    (boundary : p.x = 0 ∨ p.x = symmetricFoldChunk last + 2 ∨ p.y = 0 ∨ p.y = 7) :
    let coordinate := (symmetricFoldSample ⟨last, symmetricFoldChunk last⟩ (p, rest)).1
    coordinate = 0 ∨ coordinate = last := by
  rcases p with ⟨x, y⟩
  change x = 0 ∨ x = symmetricFoldChunk last + 2 ∨ y = 0 ∨ y = 7 at boundary
  rcases boundary with rfl | rfl | rfl | rfl
  · left
    simp [symmetricFoldSample, paddedSample, foldSample, snakeBoundary_left _ _ offCap, symmetricPad]
  · right
    simp only [symmetricFoldSample, paddedSample, foldSample,
      snakeBoundary_right _ _ (symmetricFoldChunk_side large odd) offCap, symmetricFoldChunk_exact, symmetricPad]
    exact min_eq_left (by omega)
  · simp [snakeCap] at offCap
  · simp [snakeCap] at offCap

theorem symmetricFoldLabels_antipodal {last : Nat} (large : 7 < last) (odd : last % 2 = 1)
    (reflect : Other → Other) (boundary : Other → Prop) (old : Nat × Other → Axis → Bool)
    (antipodal : ∀ oldX rest axis, oldX ≤ last → (oldX = 0 ∨ oldX = last ∨ boundary rest) →
      old (last - oldX, reflect rest) axis = !(old (oldX, rest) axis))
    (p : GridPoint) (rest : Other) (hx : p.x ≤ symmetricFoldChunk last + 2) (hy : p.y ≤ 7)
    (onBoundary : p.x = 0 ∨ p.x = symmetricFoldChunk last + 2 ∨ p.y = 0 ∨ p.y = 7 ∨ boundary rest)
    (axis : Option Axis) :
    symmetricFoldLabels ⟨last, symmetricFoldChunk last⟩ old (snakeReflection (symmetricFoldChunk last) p, reflect rest) axis =
      !(symmetricFoldLabels ⟨last, symmetricFoldChunk last⟩ old (p, rest) axis) := by
  have exactSize := symmetricFoldChunk_exact last
  apply foldLabels_antipodal (symmetricFoldChunk last) (symmetricFoldChunk_side large odd) reflect boundary
    (fun q => old (paddedSample last q)) _ p rest hx hy onBoundary axis
  intro k other a _ edge
  have fit : symmetricPad last (symmetricFoldMargin last) k ≤ last := min_le_left ..
  have sum := symmetricPad_reflect last (symmetricFoldMargin last) k
  rw [← exactSize] at sum
  have reflected : symmetricPad last (symmetricFoldMargin last) (3 * symmetricFoldChunk last - k) =
      last - symmetricPad last (symmetricFoldMargin last) k := by omega
  have originalEdge : symmetricPad last (symmetricFoldMargin last) k = 0 ∨
      symmetricPad last (symmetricFoldMargin last) k = last ∨ boundary other := by
    rcases edge with rfl | rfl | edge
    · exact Or.inl (by simp [symmetricPad])
    · right; left
      unfold symmetricPad
      rw [min_eq_left (by omega)]
    · exact Or.inr (Or.inr edge)
  simpa only [paddedSample, reflected] using antipodal _ other a fit originalEdge

theorem symmetricFoldLabels_recovers {last : Nat} (large : 7 < last) (odd : last % 2 = 1)
    (old : Nat × Other → Axis → Bool) (samples : List (GridPoint × Other))
    (bounds : ∀ p ∈ samples, p.1.x ≤ symmetricFoldChunk last + 2 ∧ p.1.y ≤ 7)
    (near : ∀ p ∈ samples, ∀ q ∈ samples, closeGridPoints p.1 q.1)
    (covers : signCovering (symmetricFoldLabels ⟨last, symmetricFoldChunk last⟩ old) samples) :
    let restored := samples.map (symmetricFoldSample ⟨last, symmetricFoldChunk last⟩)
    signCovering old restored ∧ ∀ p ∈ restored, p.1 ≤ last ∧ ∀ q ∈ restored, p.1 ≤ q.1 + 1 := by
  let s := symmetricFoldChunk last
  let step : FoldStep := ⟨3 * s, s⟩
  have side : 3 ≤ s := symmetricFoldChunk_side large odd
  let padded := fun q => old (paddedSample last q)
  have clip : ∀ p ∈ samples, clippedFoldSample step p = foldSample s p := by
    intro p member
    obtain ⟨hx, hy⟩ := bounds p member
    have sum := snakeDecode_reflect s p.1 side hx hy
    have inside : snakeDecode s p.1 ≤ 3 * s := by omega
    simp [clippedFoldSample, foldSample, step, min_eq_right inside]
  have labelAgreement : ∀ p ∈ samples, ∀ a,
      clippedFoldLabels step padded (fun q _ => snakeDirection s q.1) p a =
        symmetricFoldLabels ⟨last, s⟩ old p a := by
    intro p member axis
    have clipEq := congrArg Prod.fst (clip p member)
    simp [clippedFoldSample, foldSample, step] at clipEq
    cases axis <;> simp [clippedFoldLabels, symmetricFoldLabels, foldLabels, step, padded, min_eq_right clipEq]
  have clipped : signCovering (clippedFoldLabels step padded (fun q _ => snakeDirection s q.1)) samples := by
    intro axis
    obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := covers axis
    exact ⟨⟨p, hp, (labelAgreement p hp axis).trans yes⟩, q, hq, (labelAgreement q hq axis).trans no⟩
  obtain ⟨signs, close⟩ := clippedFold_recovers step side padded (fun q _ => snakeDirection s q.1) samples bounds near clipped
  have same : samples.map (clippedFoldSample step) = samples.map (foldSample s) := List.map_congr_left clip
  rw [same] at signs close
  have restored_eq : samples.map (symmetricFoldSample ⟨last, s⟩) =
      (samples.map (foldSample s)).map (paddedSample last) := by
    rw [List.map_map]
    rfl
  dsimp only
  rw [restored_eq]
  constructor
  · intro axis
    obtain ⟨⟨p, hp, yes⟩, q, hq, no⟩ := signs axis
    exact ⟨⟨paddedSample last p, List.mem_map_of_mem hp, yes⟩,
      paddedSample last q, List.mem_map_of_mem hq, no⟩
  · intro p hp
    obtain ⟨beforeP, memberP, rfl⟩ := List.mem_map.mp hp
    refine ⟨min_le_left .., ?_⟩
    intro q hq
    obtain ⟨beforeQ, memberQ, rfl⟩ := List.mem_map.mp hq
    exact symmetricPad_near _ _ _ _ ((close beforeP memberP).2 beforeQ memberQ)

end TFNP.PlanarPath
