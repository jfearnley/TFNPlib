import TFNP.Reductions.TuckerToLeaf.EndpointCofaces
import TFNP.Reductions.TuckerToLeaf.RankGaps

/-! # The two cofaces that fill an internal rank gap -/

namespace TFNP.Tucker

private theorem adjacentCoords {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    {i : Nat} (inside : i+1 < face.length) :
    List.Forall₂ (fun a b => a ≤ b ∧ b ≤ a + 1) (face[i]'(by omega)) face[i+1] := by
  let p := face[i]'(by omega)
  let q := face[i+1]
  have inP : p ∈ face := List.getElem_mem _
  have inQ : q ∈ face := List.getElem_mem _
  have pw := (faceValid_point bounds face good p inP).length_eq
  have qw := (faceValid_point bounds face good q inQ).length_eq
  have ordered := ((List.isChain_iff_getElem.mp (faceValid_ordered _ _ good)) i inside).1
  apply List.forall₂_of_length_eq_of_get (pw.trans qw.symm)
  intro j hp hq
  have width : j < ((p.zip bounds).zip (q.zip bounds)).length := by
    simpa only [List.length_zip, pw, qw, min_self] using (pw ▸ hp : j < bounds.length)
  have close := faceValid_vertices_near bounds face good p q inP inQ _ (List.getElem_mem width)
  change p[j] ≤ q[j] ∧ q[j] ≤ p[j] + 1
  exact ⟨ordered.get hp hq, by simpa only [List.getElem_zip] using close.2⟩

private theorem endpoint_insert_increases_rise {face : LatticeFace} (nonempty : face ≠ [])
    (point : LatticePoint) {j : Nat} (endPosition : j = 0 ∨ j = face.length)
    (ordered : (face.insertIdx j point).IsChain PointBelow) :
    (face.getLastD []).sum + ((face.insertIdx j point).headD []).sum <
      ((face.insertIdx j point).getLastD []).sum + (face.headD []).sum := by
  rcases endPosition with rfl | rfl
  · cases face with
    | nil => contradiction
    | cons p tail =>
      have up := (List.isChain_cons_cons.mp ordered).1.sum_lt
      have sameLast : (point :: p :: tail).getLastD [] = (p :: tail).getLastD [] := by cases tail <;> rfl
      rw [List.insertIdx_zero, sameLast]
      simp only [List.headD_cons]
      omega
  · rw [List.insertIdx_length_self] at ordered ⊢
    obtain ⟨_, _, next⟩ := List.isChain_append.mp ordered
    have someLast : face.getLast? = some (face.getLastD []) := by
      rw [List.getLast?_eq_some_getLast nonempty, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast nonempty]
      rfl
    have up := (next (face.getLastD []) someLast point (by rfl)).sum_lt
    have sameHead : (face ++ [point]).headD [] = face.headD [] := by
      cases face with
      | nil => contradiction
      | cons p tail => rfl
    rw [sameHead, List.getLastD_concat]
    omega

/-- At maximum rise the face has one internal gap. The two orders of its coordinate
increments describe exactly the full cofaces in the same carrier. -/
theorem sameCarrier_cofaces_length_of_full_rise {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + (faceCarrier bounds face).1) :
    (cofacesInCarrier bounds face (faceCarrier bounds face)).length = 2 := by
  have nonempty := faceValid_nonempty _ _ good
  have length := List.length_pos_iff.mpr nonempty
  have width : face.length = (faceCarrier bounds face).1 := by unfold faceDimension at codim; omega
  obtain ⟨i, inside, two, only⟩ := faceSteps_unique_gap good codim rise
  let lo := face[i]'(by omega)
  obtain ⟨a, b, aFit, bFit, different, built⟩ := points_two_steps (adjacentCoords good inside) two
  change a < lo.length at aFit
  change b < lo.length at bFit
  let p := lo.modify a (· + 1)
  let q := lo.modify b (· + 1)
  have between := point_between_two_steps aFit bFit different built two
  have validOf (t : LatticePoint) (among : t = p ∨ t = q) : faceValid bounds (face.insertIdx (i+1) t) = true := by
    have ⟨left, right⟩ := (between t).mpr among
    exact faceValid_insert_between good t inside left right
  have sameCarrier (t : LatticePoint) : faceCarrier bounds (face.insertIdx (i+1) t) = faceCarrier bounds face := by
    unfold faceCarrier
    rw [faceSpans_insert_between bounds face t inside]
  let graph := cofacesInCarrier bounds face (faceCarrier bounds face)
  let outs := [canonicalFace bounds (face.insertIdx (i+1) p), canonicalFace bounds (face.insertIdx (i+1) q)]
  have contained (t : LatticePoint) (among : t = p ∨ t = q) : canonicalFace bounds (face.insertIdx (i+1) t) ∈ graph := by
    apply (mem_cofacesInCarrier bounds face _ _ nonempty width).mpr
    refine ⟨_, i+1, ?_, List.eraseIdx_insertIdx_self _, validOf t among, sameCarrier t, rfl⟩
    rw [List.length_insertIdx_of_le_length inside.le]
    omega
  have distinct : p ≠ q := by
    intro eq
    have read : p[a]'(by simpa [p] using aFit) = q[a]'(by simpa [q] using aFit) := getElem_congr_coll eq
    change (lo.modify a (· + 1))[a]'(by simpa using aFit) =
      (lo.modify b (· + 1))[a]'(by simpa using aFit) at read
    rw [List.getElem_modify_eq, List.getElem_modify_ne _ _ (Ne.symm different)] at read
    omega
  have outsNodup : outs.Nodup := by
    refine List.nodup_cons.mpr ⟨?_, by simp⟩
    intro assumed
    have eq := List.mem_singleton.mp assumed
    have faceEq := canonicalFace_injective_at_carrier (validOf p (Or.inl rfl)) (validOf q (Or.inr rfl))
      ((sameCarrier p).trans (sameCarrier q).symm) eq
    have read := congrArg (fun r : LatticeFace => r[i+1]?) faceEq
    simp only [List.getElem?_insertIdx_self, inside.le, ↓reduceIte, Option.some.injEq] at read
    exact distinct read
  have members (n : LatticeFace) : n ∈ graph ↔ n ∈ outs := by
    constructor
    · intro member
      obtain ⟨higher, j, fits, erase, valid, carrier, canonical⟩ :=
        (mem_cofacesInCarrier bounds face n _ nonempty width).mp member
      have hlen : face.length + 1 = higher.length := by
        have e : face.length = higher.length - 1 := by rw [← erase, List.length_eraseIdx_of_lt fits]
        omega
      let point := higher[j]
      have insert : face.insertIdx j point = higher := by rw [← erase]; exact List.insertIdx_eraseIdx_getElem fits
      have ordered := faceValid_ordered bounds higher valid
      have internal : 0 < j ∧ j < face.length := by
        by_contra! missing
        have endpoint : j = 0 ∨ j = face.length := by omega
        have grows := endpoint_insert_increases_rise nonempty point endpoint (insert.symm ▸ ordered)
        rw [insert] at grows
        have budget := faceValid_rank_budget bounds higher valid
        rw [carrier] at budget
        omega
      let k := j-1
      have atK : k+1 = j := by omega
      have kFits : k+1 < face.length := atK.symm ▸ internal.2
      have upperFits : j+1 < higher.length := by omega
      have pRead : (face[k]'(by omega)) = higher[k]'(by omega) := by
        have kl : k < (higher.eraseIdx j).length := by rw [erase]; omega
        simpa only [erase] using List.getElem_eraseIdx_of_lt kl (by omega : k < j)
      have qRead : face[k+1] = higher[j+1] := by
        have kl : k+1 < (higher.eraseIdx j).length := by rw [erase]; exact kFits
        simpa only [erase, atK] using List.getElem_eraseIdx_of_ge kl atK.ge
      have up := List.isChain_iff_getElem.mp ordered
      have before : PointBelow (face[k]'(by omega)) point := by
        rw [pRead]
        simpa only [atK] using up k (by omega)
      have after : PointBelow point face[k+1] := by rw [qRead]; exact up j upperFits
      have budget := faceValid_rank_budget bounds higher valid
      rw [carrier, ← width] at budget
      have unit := List.isChain_iff_getElem.mp (unitSteps_of_rank_budget higher ordered (by omega))
      have first : higher[j].sum = (higher[k]'(by omega)).sum + 1 := by
        simpa only [atK] using unit k (by omega : k+1 < higher.length)
      have second := unit j upperFits
      have gap : face[k+1].sum = (face[k]'(by omega)).sum + 2 := by rw [pRead, qRead]; omega
      have same := only k kFits gap
      have jEq : j = i+1 := by omega
      have which := (between point).mp (by simpa only [same] using And.intro before after)
      have result : n = canonicalFace bounds (face.insertIdx (i+1) point) := by
        rw [← jEq, insert]
        exact canonical.symm
      rcases which with eq | eq
      · exact List.mem_cons.mpr (Or.inl (result.trans (congrArg (fun r => canonicalFace bounds (face.insertIdx (i+1) r)) eq)))
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr
          (result.trans (congrArg (fun r => canonicalFace bounds (face.insertIdx (i+1) r)) eq))))
    · intro member
      rcases (show n = _ ∨ n = _ by simpa [outs] using member) with rfl | rfl
      · exact contained p (Or.inl rfl)
      · exact contained q (Or.inr rfl)
  have perm := (List.perm_ext_iff_of_nodup (cofacesInCarrier_nodup _ _ nonempty _) outsNodup).mpr members
  exact perm.length_eq

end TFNP.Tucker
