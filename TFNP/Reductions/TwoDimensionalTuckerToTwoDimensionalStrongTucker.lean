import TFNP.Problems.Tucker.Square

/-!
# Two-dimensional Tucker reduces to two-dimensional Strong Tucker

Use the same two output bits. Their first bit gives the sign of the
ordinary label, and equality of the two bits selects its axis. Negating
both sign-vector coordinates therefore negates the ordinary label.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Theorem 4.4 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011#page=14).
-/

namespace TFNP.Tucker

open PTime.Encoding

private theorem complementary_fits (x : Instance) (p q : Bits)
    (wp : p.length = x.labeling.inputWidth) (wq : q.length = x.labeling.inputWidth) :
    (Answer.complementary p q).encodedLength ≤ x.cutoff := by
  have h := Nat.mul_le_mul_left (x.labeling.inputWidth + 1)
    (show 1 ≤ x.labeling.inputWidth + 1 from Nat.succ_pos _)
  simp only [Answer.encodedLength, Instance.cutoff, wp, wq, Nat.mul_one] at h ⊢
  omega

private def recoverSquare : Answer → Answer
  | .signCluster (p :: q :: _) => .complementary p q
  | answer => answer

private def recover (input : Instance × Answer) : Answer := recoverSquare input.2

private theorem square_correct (x : Instance) (a : Answer)
    (h : IsSolution .strongSquare x a) : IsSolution .square x (recover (x, a)) := by
  cases a with
  | invalidInstance => exact h
  | complementary p q => simp [IsSolution, checkWith, Variant.usesSigns] at h
  | boundaryViolation p q =>
    have valid : x.valid .square = true := by
      change x.valid .strongSquare = true
      simp only [IsSolution, checkWith, Bool.and_eq_true] at h
      tauto
    simpa only [IsSolution, checkWith, recover, recoverSquare, opposite_square x valid,
      show x.valid .square = x.valid .strongSquare from rfl] using h
  | signCluster points =>
    simp only [IsSolution, checkWith, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have valid : x.valid .square = true := by change x.valid .strongSquare = true; tauto
    have size : points.length = 2 := h.1.1.1.2.trans (square_width x valid).1
    rcases points with _ | ⟨p, _ | ⟨q, tail⟩⟩
    · simp at size
    · simp at size
    have empty : tail.length = 0 := by simp only [List.length_cons] at size; omega
    obtain rfl := List.length_eq_zero_iff.mp empty
    have pointP : pointValid x p = true := by
      have hp := List.all_eq_true.mp h.1.1.2
      exact hp p (by simp)
    have pointQ : pointValid x q = true := by
      have hq := List.all_eq_true.mp h.1.1.2
      exact hq q (by simp)
    have nearby : near x p q = true := by
      have edges := List.all_eq_true.mp h.1.2 p (by simp)
      exact List.all_eq_true.mp edges q (by simp)
    have wp : p.length = x.labeling.inputWidth := by simpa only [pointValid, Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp pointP).1
    have wq : q.length = x.labeling.inputWidth := by simpa only [pointValid, Bool.and_eq_true, beq_iff_eq] using (Bool.and_eq_true_iff.mp pointQ).1
    have opos := cluster_opposite x valid p q h.2
    simp [recover, recoverSquare, IsSolution, checkWith, valid, complementary_fits x p q wp wq,
      Variant.usesSigns, pointP, pointQ, nearby, opos]

ptime_encoding squareRecoveryEncoding : Instance × Answer
ptime_compile_compact recover

def squareToStrongSquare : Reduction (problem .square) (problem .strongSquare) :=
  Reduction.ofCompiled id recover ⟨PTime.TM.Certificate.identity Instance.binaryEncoding⟩
    (PairInput.ofCanonical squareRecoveryEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recover_tm_certificate⟩ square_correct

end TFNP.Tucker
