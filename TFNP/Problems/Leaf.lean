import TFNP.Data.Circuit.Boolean
import TFNP.Data.Finite

/-!
# Leaf

Two circuits give candidate neighbors on fixed-width vertices. Keep a
candidate if it is distinct from the vertex and lists the vertex in return.
Duplicate candidates count once. A solution is a second leaf when zero is
a leaf. Invalid inputs also have an explicit answer.

## References

Papadimitriou, [On the complexity of the parity argument](https://doi.org/10.1006/jcss.1994.1004).
-/

namespace TFNP.Leaf

open PTime PTime.Encoding

structure Instance where
  first : BooleanCircuit
  second : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | vertex (v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.lists (x : Instance) (v w : Bits) : Bool :=
  x.first.eval v == w || x.second.eval v == w

def Instance.adjacent (x : Instance) (v w : Bits) : Bool :=
  !(v == w) && x.lists v w && x.lists w v

def Instance.neighbors (x : Instance) (v : Bits) : List Bits :=
  let first := x.first.eval v
  let second := x.second.eval v
  (if x.adjacent v first then [first] else []) ++
    (if x.adjacent v second && !(first == second) then [second] else [])

def Instance.valid (x : Instance) : Bool :=
  x.first.validSelfMap && x.second.validSelfMap &&
    x.first.inputWidth == x.second.inputWidth && (x.neighbors x.first.zero).length == 1

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .vertex v) =>
      x.valid && v.length == x.first.inputWidth && !(v == x.first.zero) &&
      (x.neighbors v).length == 1

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 4 1).eval (Instance.binaryEncoding.encode x).length := by
  have size : x.first.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
    rcases x with ⟨first, second⟩
    have h := first.inputWidth_le_size
    change first.inputWidth ≤ (constructor 0 (BooleanCircuit.binaryEncoding.encode first ++
      (BooleanCircuit.binaryEncoding.encode second ++ []))).length
    simp only [constructor, List.length_append]
    omega
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | vertex v =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have hv := h.1.1.2
    change (constructor 1 (vertexEncoding.encode v ++ [])).length ≤ _
    have tag : (encodeNat 1).length = 3 := by simp [encodeNat, digits, frame]
    simp only [constructor, List.append_nil, List.length_append, tag, BooleanCircuit.vertex_size,
      TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨4, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

theorem Instance.mem_neighbors (x : Instance) (v w : Bits) :
    w ∈ x.neighbors v ↔ x.adjacent v w = true := by
  unfold neighbors
  let a := x.first.eval v
  let b := x.second.eval v
  change w ∈ (if x.adjacent v a then [a] else []) ++
    (if x.adjacent v b && !(a == b) then [b] else []) ↔ _
  have listed (h : x.adjacent v w = true) : w = a ∨ w = b := by
    simp only [adjacent, lists, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact h.1.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)
  have firstMem : ∀ (y : Bits) (p : Bool), w ∈ (if p then [y] else []) ↔
      p = true ∧ w = y := by
    intro y p
    cases p <;> simp
  rw [List.mem_append, firstMem, firstMem]
  constructor
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact h
    · simp only [Bool.and_eq_true] at h
      exact h.1
  · intro h
    rcases listed h with sameA | sameB
    · exact Or.inl ⟨sameA ▸ h, sameA⟩
    · by_cases same : a = b
      · have wa := sameB.trans same.symm
        exact Or.inl ⟨wa ▸ h, wa⟩
      · exact Or.inr ⟨by simp [sameB ▸ h, same], sameB⟩

theorem Instance.neighbors_nodup (x : Instance) (v : Bits) : (x.neighbors v).Nodup := by
  unfold neighbors
  dsimp only
  split <;> split <;>
    simp_all [Bool.and_eq_true]

theorem Instance.neighbors_length_le (x : Instance) (v : Bits) : (x.neighbors v).length ≤ 2 := by
  unfold neighbors
  dsimp only
  split <;> split <;> simp

private def graph (x : Instance) : SimpleGraph (List.Vector Bool x.first.inputWidth) where
  Adj v w := x.adjacent v.val w.val = true
  symm := by
    constructor
    intro v w h
    simp only [Instance.adjacent, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h ⊢
    exact ⟨⟨h.1.1.symm, h.2⟩, h.1.2⟩
  loopless := by constructor; intro v; simp [Instance.adjacent]

private theorem graph_degree (x : Instance) (v : List.Vector Bool x.first.inputWidth)
    (firstWidth : x.first.outputWidth = x.first.inputWidth)
    (secondWidth : x.second.outputWidth = x.first.inputWidth)
    [DecidableRel (graph x).Adj] :
    (graph x).degree v = (x.neighbors v.val).length := by
  classical
  have lengths (w : Bits) (hw : w ∈ x.neighbors v.val) : w.length = x.first.inputWidth := by
    have h := (x.mem_neighbors v.val w).mp hw
    simp only [Instance.adjacent, Instance.lists, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h.1.2 with left | right
    · rw [← left, BooleanCircuit.eval_length, firstWidth]
    · rw [← right, BooleanCircuit.eval_length, secondWidth]
  let embed (w : {w // w ∈ x.neighbors v.val}) : List.Vector Bool x.first.inputWidth :=
    ⟨w.val, lengths w.val w.property⟩
  let neighbors := (x.neighbors v.val).attach.map embed
  have nodup : neighbors.Nodup := by
    apply List.Nodup.map
    · intro a b h
      exact Subtype.ext (congrArg (fun w : List.Vector Bool x.first.inputWidth => w.val) h)
    · exact (List.nodup_attach).mpr (x.neighbors_nodup v.val)
  have eqn : (graph x).neighborFinset v = neighbors.toFinset := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, List.mem_toFinset]
    change x.adjacent v.val w.val = true ↔ w ∈ neighbors
    rw [← x.mem_neighbors]
    change _ ↔ w ∈ (x.neighbors v.val).attach.map embed
    rw [List.mem_map]
    simp only [List.mem_attach, true_and]
    constructor
    · intro hw
      exact ⟨⟨w.val, hw⟩, Subtype.ext rfl⟩
    · rintro ⟨z, hz⟩
      exact (congrArg Subtype.val hz) ▸ z.property
  rw [← SimpleGraph.card_neighborFinset_eq_degree, eqn]
  rw [List.toFinset_card_of_nodup nodup]
  change ((x.neighbors v.val).attach.map embed).length = _
  rw [List.length_map, List.length_attach]

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · classical
    have parts := valid
    simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at parts
    have firstWidth : x.first.outputWidth = x.first.inputWidth := by
      have h := parts.1.1.1
      simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.symm
    have secondWidth : x.second.outputWidth = x.first.inputWidth := by
      have h := parts.1.1.2
      simp only [BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at h
      exact h.2.symm.trans parts.1.2.symm
    let zero : List.Vector Bool x.first.inputWidth := ⟨x.first.zero, x.first.zero_length⟩
    have startDegree : (graph x).degree zero = 1 :=
      (graph_degree x zero firstWidth secondWidth).trans parts.2
    obtain ⟨v, diff, odd⟩ := (graph x).exists_ne_odd_degree_of_exists_odd_degree zero
      (by rw [startDegree]; exact ⟨0, rfl⟩)
    rw [graph_degree x v firstWidth secondWidth] at odd
    have bound := x.neighbors_length_le v.val
    obtain ⟨k, hk⟩ := odd
    have degreeOne : (x.neighbors v.val).length = 1 := by omega
    have diffBits : v.val ≠ x.first.zero := fun same => diff (Subtype.ext same)
    refine ⟨.vertex v.val, ?_⟩
    change check (x, .vertex v.val) = true
    simp [check, valid, v.property, diffBits, degreeOne]
  · exact ⟨.invalidInstance, by change !x.valid = true; simp [valid]⟩

end TFNP.Leaf

namespace TFNP

def leaf : TFNPProblem := ⟨⟨Leaf.problem, ⟨Leaf.verifier⟩⟩, Leaf.total⟩

end TFNP
