import TFNP.Reductions.TuckerToLeaf.DistinctFacets

/-! # Distinct accepted coface insertions give distinct neighbors -/

namespace TFNP.Tucker

private def cofaceKeys (face : LatticeFace) : List (Nat × Nat) :=
  (List.range (face.length + 1)).flatMap fun i =>
    (List.range (extensionAnchor face i).length).map (i, ·)

private def keyCoface (face : LatticeFace) (key : Nat × Nat) : LatticeFace :=
  let anchor := extensionAnchor face key.1
  let step : Nat → Nat := if key.1 = 0 then (· - 1) else (· + 1)
  face.insertIdx key.1 (anchor.modify key.2 step)

private theorem cofaceKeys_spec (face : LatticeFace) (k : Nat × Nat) (hk : k ∈ cofaceKeys face) :
    k.1 ≤ face.length ∧ k.2 < (extensionAnchor face k.1).length := by
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp hi), List.mem_range.mp hj⟩

private theorem cofaceKeys_nodup (face : LatticeFace) : (cofaceKeys face).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => List.nodup_range.map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply List.nodup_range.imp
  intro i j ne k inI inJ
  obtain ⟨_, _, eqI⟩ := List.mem_map.mp inI
  obtain ⟨_, _, eqJ⟩ := List.mem_map.mp inJ
  exact ne (congrArg Prod.fst (eqI.trans eqJ.symm))

private theorem nodup_filterMap_on {α β : Type} {keys : List α} {emit : α → Option β} (nodup : keys.Nodup)
    (inj : ∀ k ∈ keys, ∀ j ∈ keys, ∀ val, emit k = some val → emit j = some val → k = j) :
    (keys.filterMap emit).Nodup := by
  induction keys with
  | nil => simp
  | cons k rest ih =>
    obtain ⟨fresh, restNodup⟩ := List.nodup_cons.mp nodup
    have sub := ih restNodup
      (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
    cases eq : emit k with
    | none => simpa [eq] using sub
    | some val =>
      simp only [List.filterMap_cons, eq, List.nodup_cons]
      refine ⟨?_, sub⟩
      intro present
      obtain ⟨j, inRest, yields⟩ := List.mem_filterMap.mp present
      exact fresh ((inj j (List.mem_cons_of_mem _ inRest) k (by simp) val yields eq) ▸ inRest)

private theorem anchor_mem {face : LatticeFace} (nonempty : face ≠ []) (i : Nat) (fits : i ≤ face.length) :
    extensionAnchor face i ∈ face := by
  cases i with
  | zero => exact faceHead_mem face nonempty
  | succ i =>
    have hi : i < face.length := by omega
    simpa only [extensionAnchor, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem hi,
      Option.getD_some] using List.getElem_mem hi

private theorem changed_axis_unique (anchor : LatticePoint) (step : Nat → Nat) {a b : Nat}
    (fits : a < anchor.length) (nontrivial : anchor.modify a step ≠ anchor)
    (same : anchor.modify a step = anchor.modify b step) : a = b := by
  by_contra different
  have h := congrArg (fun l : LatticePoint => l[a]?) same
  rw [List.getElem?_modify_eq, List.getElem?_modify_ne step anchor (Ne.symm different), List.getElem?_eq_getElem fits] at h
  have noChange : step anchor[a] = anchor[a] := Option.some.inj h
  apply nontrivial
  rw [List.modify_eq_set, List.getElem?_eq_getElem fits, Option.getD_some, noChange, List.set_getElem_self fits]

private theorem keyCoface_injective_of_valid {bounds : List Nat} {face : LatticeFace} (nonempty : face ≠ [])
    {a b : Nat × Nat} (ha : a ∈ cofaceKeys face) (hb : b ∈ cofaceKeys face)
    (valid : faceValid bounds (keyCoface face a) = true) (eq : keyCoface face a = keyCoface face b) : a = b := by
  obtain ⟨hi, hAxis⟩ := cofaceKeys_spec face a ha
  obtain ⟨hj, _⟩ := cofaceKeys_spec face b hb
  let higher := keyCoface face a
  have fitsA : a.1 < higher.length := by
    change a.1 < (face.insertIdx a.1 _).length
    rw [List.length_insertIdx_of_le_length hi]
    omega
  have erasedA : higher.eraseIdx a.1 = face := List.eraseIdx_insertIdx_self _
  have erasedB : higher.eraseIdx b.1 = face := by
    rw [show higher = keyCoface face b from eq]
    exact List.eraseIdx_insertIdx_self _
  have position := eraseIdx_injective_on_valid valid fitsA (erasedA.trans erasedB.symm)
  let anchor := extensionAnchor face a.1
  let step : Nat → Nat := if a.1 = 0 then (· - 1) else (· + 1)
  have same : face.insertIdx a.1 (anchor.modify a.2 step) = face.insertIdx a.1 (anchor.modify b.2 step) := by
    simpa only [keyCoface, ← position] using eq
  have points := congrArg (fun l : LatticeFace => l[a.1]?) same
  simp only [List.getElem?_insertIdx_self, hi, ↓reduceIte, Option.some.injEq] at points
  have nontrivial : anchor.modify a.2 step ≠ anchor := by
    intro unchanged
    have distinct := validFace_nodup valid
    change (face.insertIdx a.1 (anchor.modify a.2 step)).Nodup at distinct
    rw [unchanged] at distinct
    have fresh := (List.nodup_cons.mp ((List.perm_insertIdx anchor face hi).nodup distinct)).1
    exact fresh (anchor_mem nonempty a.1 hi)
  exact Prod.ext position (changed_axis_unique anchor step hAxis nontrivial points)

theorem canonicalFace_injective_at_carrier {bounds : List Nat} {p q : LatticeFace}
    (pOK : faceValid bounds p = true) (qOK : faceValid bounds q = true)
    (carrier : faceCarrier bounds p = faceCarrier bounds q)
    (eq : canonicalFace bounds p = canonicalFace bounds q) : p = q := by
  by_cases positive : (faceCarrier bounds q).2 = true
  · simpa [canonicalFace, carrier, positive] using eq
  · have same : reflectFace bounds p = reflectFace bounds q := by
      simpa [canonicalFace, carrier, positive] using eq
    rw [← reflectFace_twice _ _ pOK, ← reflectFace_twice _ _ qOK, same]

theorem cofacesInCarrier_nodup (bounds : List Nat) (face : LatticeFace) (nonempty : face ≠ [])
    (carrier : Nat × Bool) : (cofacesInCarrier bounds face carrier).Nodup := by
  let output (higher : LatticeFace) :=
    if faceValid bounds higher && faceCarrier bounds higher == carrier then some (canonicalFace bounds higher) else none
  have build : unitCofaceCandidates face = (cofaceKeys face).map (fun k => (keyCoface face k, k.1)) := by
    simp only [unitCofaceCandidates, cofaceKeys, List.map_flatMap, List.map_map, Function.comp_def, keyCoface]
    congr 1
    funext i
    by_cases zero : i = 0 <;> simp [zero]
  change ((unitCofaceCandidates face).filterMap (fun k => output k.1)).Nodup
  rw [build, List.filterMap_map]
  refine nodup_filterMap_on (cofaceKeys_nodup face) ?_
  intro a ha b hb value aValue bValue
  change output (keyCoface face a) = some value at aValue
  change output (keyCoface face b) = some value at bValue
  have accepted {higher} (h : output higher = some value) :
      faceValid bounds higher = true ∧ faceCarrier bounds higher = carrier ∧ canonicalFace bounds higher = value := by
    unfold output at h
    split at h
    · rename_i yes
      obtain ⟨good, matchesCarrier⟩ := Bool.and_eq_true_iff.mp yes
      exact ⟨good, beq_iff_eq.mp matchesCarrier, Option.some.inj h⟩
    · contradiction
  obtain ⟨aOK, aRank, av⟩ := accepted aValue
  obtain ⟨bOK, bRank, bv⟩ := accepted bValue
  have decoded := canonicalFace_injective_at_carrier aOK bOK (aRank.trans bRank.symm) (av.trans bv.symm)
  exact keyCoface_injective_of_valid nonempty ha hb aOK decoded

end TFNP.Tucker
