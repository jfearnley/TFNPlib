import TFNP.Reductions.TuckerToLeaf.ParityGraph

/-! # Recover a Tucker answer from a complementary pair in a parity-graph face -/

namespace TFNP.Tucker

private theorem coordinate_order_trans (a b c : LatticePoint)
    (ab : List.Forall₂ (· ≤ ·) a b) (bc : List.Forall₂ (· ≤ ·) b c) : List.Forall₂ (· ≤ ·) a c := by
  apply List.forall₂_of_length_eq_of_get (ab.length_eq.trans bc.length_eq)
  intro i ha hc
  have hb : i < b.length := ab.length_eq ▸ ha
  exact (ab.get ha hb).trans (bc.get hb hc)

private theorem pointBelow_trans (a b c : LatticePoint) (ab : PointBelow a b) (bc : PointBelow b c) : PointBelow a c :=
  ⟨coordinate_order_trans a b c ab.1 bc.1, fun eq => (ab.sum_lt.trans bc.sum_lt).ne (congrArg List.sum eq)⟩

theorem boundsBetweenEndpoints (face : LatticeFace) (ordered : face.IsChain PointBelow)
    (p : LatticePoint) (present : p ∈ face) :
    List.Forall₂ (· ≤ ·) (face.headD []) p ∧ List.Forall₂ (· ≤ ·) p (face.getLastD []) := by
  let transitive : IsTrans LatticePoint PointBelow := ⟨pointBelow_trans⟩
  have comparable := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp ordered)
  obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp present
  have positive : 0 < face.length := by omega
  have lastFits : face.length - 1 < face.length := by omega
  have first : face.headD [] = face[0] := by cases face <;> simp_all
  have last : face.getLastD [] = face[face.length - 1] := by
    simp only [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getElem?_eq_getElem lastFits, Option.getD_some]
  have refl (point : LatticePoint) : List.Forall₂ (· ≤ ·) point point :=
    List.forall₂_of_length_eq_of_get rfl (fun _ _ _ => le_rfl)
  rw [first, last]
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | after
    · exact refl _
    · exact (comparable 0 i positive fits after).1
  · have bound : i ≤ face.length - 1 := by omega
    rcases lt_or_eq_of_le bound with before | rfl
    · exact (comparable i _ fits lastFits before).1
    · exact refl _

theorem faceValid_vertices_near (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true)
    (p q : LatticePoint) (inP : p ∈ face) (inQ : q ∈ face) :
    ∀ pair ∈ (p.zip bounds).zip (q.zip bounds),
      pair.1.1 ≤ pair.2.1 + 1 ∧ pair.2.1 ≤ pair.1.1 + 1 := by
  let first := face.headD []
  let last := face.getLastD []
  have ordered := faceValid_ordered bounds face valid
  have pWidths := (faceValid_point bounds face valid p inP).length_eq
  have qWidths := (faceValid_point bounds face valid q inQ).length_eq
  obtain ⟨firstP, lastP⟩ := boundsBetweenEndpoints face ordered p inP
  obtain ⟨firstQ, lastQ⟩ := boundsBetweenEndpoints face ordered q inQ
  have firstWidth : first.length = bounds.length := firstP.length_eq.trans pWidths
  have lastWidth : last.length = bounds.length := lastP.length_eq.symm.trans pWidths
  intro pair present
  obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp present
  have iBounds : i < bounds.length := by simpa [List.length_zip, pWidths, qWidths] using fits
  have iP : i < p.length := by rwa [pWidths]
  have iQ : i < q.length := by rwa [qWidths]
  have iFirst : i < first.length := by rwa [firstWidth]
  have iLast : i < last.length := by rwa [lastWidth]
  have loc : i < (faceSpans bounds face).length := by rwa [faceSpans_length bounds face valid]
  have hSpan := faceValid_spans bounds face valid _ (List.getElem_mem loc)
  have spanPoint : (faceSpans bounds face)[i] = ⟨first[i], last[i], bounds[i]⟩ := by
    simp only [faceSpans, axisSpans, List.getElem_zipWith, List.getElem_zip]
    rfl
  rw [spanPoint] at hSpan
  have unit : last[i] ≤ first[i] + 1 := hSpan.2.2.2
  have pAbove := firstP.get iFirst iP
  have pBelow := lastP.get iP iLast
  have qAbove := firstQ.get iFirst iQ
  have qBelow := lastQ.get iQ iLast
  change first[i] ≤ p[i] at pAbove
  change p[i] ≤ last[i] at pBelow
  change first[i] ≤ q[i] at qAbove
  change q[i] ≤ last[i] at qBelow
  simp only [List.getElem_zip]
  exact ⟨by omega, by omega⟩

theorem faceValid_sublist (bounds : List Nat) (face sub : LatticeFace) (valid : faceValid bounds face = true)
    (sublist : sub.Sublist face) (nonempty : sub ≠ []) (positive : ∀ b ∈ bounds, 0 < b) : faceValid bounds sub = true := by
  let transitive : IsTrans LatticePoint PointBelow := ⟨pointBelow_trans⟩
  have ordered : sub.IsChain PointBelow := List.isChain_iff_pairwise.mpr
    ((List.isChain_iff_pairwise.mp (faceValid_ordered bounds face valid)).sublist sublist)
  have within (p : LatticePoint) (hp : p ∈ sub) := faceValid_point bounds face valid p (sublist.subset hp)
  apply faceValid_of_parts bounds sub nonempty ordered within
  intro axis member
  let first := sub.headD []
  let last := sub.getLastD []
  have inFirst : first ∈ sub := by
    cases sub <;> simp_all [first]
  have inLast : last ∈ sub := by
    cases sub with
    | nil => contradiction
    | cons p rest => simp only [last, List.getLastD_cons]; exact List.getLastD_mem_cons
  have firstWithin := within first inFirst
  have lastWithin := within last inLast
  have lo := (boundsBetweenEndpoints sub ordered last inLast).1
  obtain ⟨i, fits, rfl⟩ := List.mem_iff_getElem.mp member
  have spanLength : (faceSpans bounds sub).length = bounds.length := by
    change (axisSpans bounds first last).length = _
    simp only [axisSpans, List.length_zipWith, List.length_zip, firstWithin.length_eq, lastWithin.length_eq, min_self]
  have iBounds : i < bounds.length := spanLength ▸ fits
  have iFirst : i < first.length := firstWithin.length_eq.symm ▸ iBounds
  have iLast : i < last.length := lastWithin.length_eq.symm ▸ iBounds
  have axisAt : (faceSpans bounds sub)[i] = ⟨first[i], last[i], bounds[i]⟩ := by
    simp only [faceSpans, axisSpans, List.getElem_zipWith, List.getElem_zip]
    rfl
  have fitsZip : i < ((first.zip bounds).zip (last.zip bounds)).length := by
    simpa only [List.length_zip, firstWithin.length_eq, lastWithin.length_eq, min_self] using iBounds
  have walls := faceValid_vertices_near bounds face valid first last (sublist.subset inFirst) (sublist.subset inLast)
    _ (List.getElem_mem fitsZip)
  rw [axisAt]
  refine ⟨positive bounds[i] (List.getElem_mem iBounds), lo.get iFirst iLast, lastWithin.get iLast iBounds, ?_⟩
  simpa only [List.getElem_zip] using walls.2

def complementaryFacePair (input : Instance × LatticeFace) : Option (LatticePoint × LatticePoint) :=
  let (x, face) := input
  let labelled := face.map fun p => (p, normalizedLabel (x, p.zip x.bounds))
  labelled.findSome? fun (p, a) => labelled.findSome? fun (q, b) =>
    if labelsOpposite a b then some (p, q) else none

theorem complementaryFacePair_sound (x : Instance) (face : LatticeFace) (p q : LatticePoint)
    (found : complementaryFacePair (x, face) = some (p, q)) :
    p ∈ face ∧ q ∈ face ∧ labelsOpposite (normalizedLabel (x, p.zip x.bounds)) (normalizedLabel (x, q.zip x.bounds)) = true := by
  obtain ⟨⟨u, a⟩, first, further⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨⟨v, b⟩, second, selected⟩ := List.exists_of_findSome?_eq_some further
  obtain ⟨u', mu, eu⟩ := List.mem_map.mp first
  obtain ⟨v', mv, ev⟩ := List.mem_map.mp second
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eu
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ev
  change (if labelsOpposite (normalizedLabel (x, u'.zip x.bounds)) (normalizedLabel (x, v'.zip x.bounds)) then
    some (u', v') else none) = some (p, q) at selected
  split at selected
  · rename_i opposite
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    exact ⟨mu, mv, opposite⟩
  · contradiction

theorem complementaryFacePair_exists (x : Instance) (face : LatticeFace)
    (existsPair : ∃ p ∈ face, ∃ q ∈ face,
      labelsOpposite (normalizedLabel (x, p.zip x.bounds)) (normalizedLabel (x, q.zip x.bounds)) = true) :
    (complementaryFacePair (x, face)).isSome = true := by
  obtain ⟨p, inP, q, inQ, opposite⟩ := existsPair
  rw [Option.isSome_iff_ne_none]
  intro empty
  simp only [complementaryFacePair, List.findSome?_eq_none_iff] at empty
  have no := empty _ (List.mem_map.mpr ⟨p, inP, rfl⟩) _ (List.mem_map.mpr ⟨q, inQ, rfl⟩)
  simp [opposite] at no

def recoverFromComplementaryFace (input : Instance × LatticeFace) : Option Answer :=
  let (x, face) := input
  (complementaryFacePair (x, face)).map fun (p, q) => recoverComplement (x, p.zip x.bounds, q.zip x.bounds)

theorem recoverFromComplementaryFace_correct (x : Instance) (valid : x.valid .grid = true)
    (face : LatticeFace) (faceOK : faceValid x.bounds face = true) (a : Answer)
    (found : recoverFromComplementaryFace (x, face) = some a) : IsSolution .grid x a := by
  simp only [recoverFromComplementaryFace] at found
  cases pair : complementaryFacePair (x, face) with
  | none => simp [pair] at found
  | some result =>
    rcases result with ⟨p, q⟩
    simp only [pair, Option.map_some, Option.some.injEq] at found
    rw [← found]
    obtain ⟨inP, inQ, opp⟩ := complementaryFacePair_sound x face p q pair
    have pOK := faceValid_point x.bounds face faceOK p inP
    have qOK := faceValid_point x.bounds face faceOK q inQ
    exact recoverComplement_correct x valid _ _ (List.map_snd_zip pOK.length_eq.ge)
      (List.map_snd_zip qOK.length_eq.ge) (fun pair hp => List.forall₂_zip pOK hp)
      (fun pair hq => List.forall₂_zip qOK hq) (faceValid_vertices_near x.bounds face faceOK p q inP inQ) opp

end TFNP.Tucker
