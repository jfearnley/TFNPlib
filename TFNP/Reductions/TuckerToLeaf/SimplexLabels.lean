import Mathlib.Data.List.Sort
import TFNP.Reductions.TuckerToLeaf.AlternatingFacets

/-! # Signed labels and the local ports of a simplex in the Tucker parity graph -/

namespace TFNP.Tucker

abbrev SignedLabel := Nat × Bool

abbrev SignedVertex := SignedLabel × Nat

def sortSignedVertices (vertices : List SignedVertex) : List SignedVertex :=
  vertices.insertionSort (fun a b => a.1.1 ≤ b.1.1)

theorem sortSignedVertices_perm (vertices : List SignedVertex) :
    (sortSignedVertices vertices).Perm vertices := List.perm_insertionSort _ _

theorem sortSignedVertices_ordered (vertices : List SignedVertex) :
    (sortSignedVertices vertices).Pairwise (fun a b => a.1.1 ≤ b.1.1) := by
  let : Std.Total (fun a b : SignedVertex => a.1.1 ≤ b.1.1) := ⟨fun a b => le_total a.1.1 b.1.1⟩
  let : IsTrans SignedVertex (fun a b => a.1.1 ≤ b.1.1) := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ _

def labelsOpposite (a b : SignedLabel) : Bool := (a.1 == b.1) && (a.2 != b.2)

def hasComplement (labels : List SignedLabel) : Bool :=
  labels.any fun a => labels.any (labelsOpposite a)

theorem hasComplement_eq_false (labels : List SignedLabel) :
    hasComplement labels = false ↔ ∀ a ∈ labels, ∀ b ∈ labels, a.1 = b.1 → a.2 = b.2 := by
  simp [hasComplement, List.any_eq_false, labelsOpposite, beq_iff_eq]

def alternatingLabels (first : Bool) (labels : List SignedLabel) : Bool :=
  alternatingFrom first (labels.map Prod.snd) &&
    (labels.zip labels.tail).all (fun (a, b) => a.1 < b.1)

private theorem chain_iff_zip (labels : List SignedLabel) :
    ((labels.zip labels.tail).all fun (a, b) => decide (a.1 < b.1)) = true ↔
      labels.IsChain (fun a b => a.1 < b.1) := by
  induction labels with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq,
        List.isChain_cons_cons]
      exact and_congr_right (fun _ => ih)

theorem alternatingLabels_distinct {first : Bool} {labels : List SignedLabel}
    (alternating : alternatingLabels first labels = true) : (labels.map Prod.fst).Nodup := by
  have strict := (chain_iff_zip labels).mp (Bool.and_eq_true_iff.mp alternating).2
  have keys := (List.isChain_map Prod.fst).mpr strict
  exact (List.isChain_iff_pairwise.mp keys).imp (fun h => h.ne)

theorem alternatingLabels_length_le {first : Bool} {labels : List SignedLabel} {axes : Nat}
    (alternating : alternatingLabels first labels = true) (valid : ∀ label ∈ labels, label.1 < axes) :
    labels.length ≤ axes := by
  have subset : labels.map Prod.fst ⊆ List.range axes := by
    intro i hi
    obtain ⟨label, hl, rfl⟩ := List.mem_map.mp hi
    exact List.mem_range.mpr (valid label hl)
  have length := (alternatingLabels_distinct alternating).length_le_of_subset subset
  simpa using length

theorem alternatingLabels_eq (labels : List SignedLabel) (first : Bool)
    (sorted : labels.Pairwise (fun a b => a.1 ≤ b.1)) (clean : hasComplement labels = false) :
    alternatingLabels first labels = alternatingFrom first (labels.map Prod.snd) := by
  apply Bool.eq_iff_iff.mpr
  simp only [alternatingLabels, Bool.and_eq_true, and_iff_left_iff_imp]
  intro alternating
  apply (chain_iff_zip labels).mpr
  have signs := ((alternatingFrom_iff first _).mp alternating).2
  have compatible := (List.isChain_map Prod.snd).mp signs
  have asc := sorted.isChain
  have distinct := (List.isChain_iff_getElem.mp compatible)
  apply List.isChain_iff_getElem.mpr
  intro i next
  have le := (List.isChain_iff_getElem.mp asc) i next
  apply lt_of_le_of_ne le
  intro equal
  apply distinct i next
  exact (hasComplement_eq_false labels).mp clean _ (List.getElem_mem (by omega : i < labels.length))
    _ (List.getElem_mem next) equal

/-- Positions in the sorted list that yield an alternating facet of the required sign. -/
def signedFacetPorts (first : Bool) (labels : List SignedLabel) : List Nat :=
  (List.range labels.length).filter fun i => alternatingLabels first (labels.eraseIdx i)

theorem signedFacetPorts_hit_complement {first : Bool} {labels : List SignedLabel} {j k : Nat}
    (jFits : j < labels.length) (kFits : k < labels.length)
    (opposite : labelsOpposite labels[j] labels[k] = true) (i : Nat) (port : i ∈ signedFacetPorts first labels) :
    i = j ∨ i = k := by
  simp only [signedFacetPorts, List.mem_filter, List.mem_range] at port
  obtain ⟨equal, different⟩ := by
    simpa only [labelsOpposite, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using opposite
  have nodup := alternatingLabels_distinct port.2
  by_contra! neither
  have fstMem : labels[j] ∈ labels.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨j, jFits, neither.1.symm, rfl⟩
  have sndMem : labels[k] ∈ labels.eraseIdx i := List.mem_eraseIdx_iff_getElem.mpr ⟨k, kFits, neither.2.symm, rfl⟩
  have inject : ∀ a ∈ labels.eraseIdx i, ∀ b ∈ labels.eraseIdx i, a.1 = b.1 → a = b :=
    List.inj_on_of_nodup_map nodup
  exact different (congrArg Prod.snd (inject _ fstMem _ sndMem equal))

theorem signedFacetPorts_length_le_two_of_complement (first : Bool) (labels : List SignedLabel)
    (complement : hasComplement labels = true) : (signedFacetPorts first labels).length ≤ 2 := by
  obtain ⟨a, inA, finds⟩ := List.any_eq_true.mp complement
  obtain ⟨b, inB, opposite⟩ := List.any_eq_true.mp finds
  obtain ⟨j, jFits, rfl⟩ := List.mem_iff_getElem.mp inA
  obtain ⟨k, kFits, rfl⟩ := List.mem_iff_getElem.mp inB
  have nodup : (signedFacetPorts first labels).Nodup := List.Nodup.filter _ List.nodup_range
  have subset : signedFacetPorts first labels ⊆ [j, k] := by
    intro i port
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using
      signedFacetPorts_hit_complement jFits kFits opposite i port
  exact nodup.length_le_of_subset subset

theorem signedFacetPorts_eq (first : Bool) (labels : List SignedLabel)
    (sorted : labels.Pairwise (fun a b => a.1 ≤ b.1)) (clean : hasComplement labels = false) :
    signedFacetPorts first labels = alternatingFacets first (labels.map Prod.snd) := by
  unfold signedFacetPorts alternatingFacets
  rw [List.length_map]
  apply congrArg (fun f => (List.range labels.length).filter f)
  funext i
  have facet := List.eraseIdx_sublist labels i
  have facetClean := (hasComplement_eq_false (labels.eraseIdx i)).mpr (fun a ha b hb =>
    (hasComplement_eq_false labels).mp clean a (facet.subset ha) b (facet.subset hb))
  rw [alternatingLabels_eq _ _ (sorted.sublist facet) facetClean, List.eraseIdx_map]

theorem signedFacetPorts_of_alternating (first : Bool) (labels : List SignedLabel)
    (long : 2 ≤ labels.length) (sorted : labels.Pairwise (fun a b => a.1 ≤ b.1))
    (clean : hasComplement labels = false) (chain : (labels.map Prod.snd).IsChain (· ≠ ·)) :
    (signedFacetPorts first labels).length = 1 := by
  rw [signedFacetPorts_eq first labels sorted clean, alternatingFacets_of_chain (by simpa using long) chain]
  rfl

theorem signedFacetPorts_of_almost_alternating (first : Bool) (labels : List SignedLabel)
    (sorted : labels.Pairwise (fun a b => a.1 ≤ b.1)) (clean : hasComplement labels = false)
    (notChain : ¬(labels.map Prod.snd).IsChain (· ≠ ·)) (port : signedFacetPorts first labels ≠ []) :
    (signedFacetPorts first labels).length = 2 := by
  rw [signedFacetPorts_eq first labels sorted clean] at port ⊢
  obtain ⟨_, perm⟩ := alternatingFacets_of_not_chain notChain port
  exact perm.length_eq

end TFNP.Tucker
