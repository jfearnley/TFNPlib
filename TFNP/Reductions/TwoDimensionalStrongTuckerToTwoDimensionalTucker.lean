import TFNP.Problems.Tucker.Square

/-! # Two-dimensional Strong Tucker reduces to two-dimensional Tucker -/

namespace TFNP.Tucker

open PTime.Encoding

private def recoverPair (input : Instance × Answer) : Answer :=
  match input.2 with
  | .complementary p q => .signCluster [p, q]
  | answer => answer

private theorem cluster_fits (x : Instance) (p q : Bits)
    (wp : p.length = x.labeling.inputWidth) (wq : q.length = x.labeling.inputWidth) :
    (Answer.signCluster [p, q]).encodedLength ≤ x.cutoff := by
  have h := Nat.mul_le_mul_left (x.labeling.inputWidth + 1)
    (show 1 ≤ x.labeling.inputWidth + 1 from Nat.succ_pos _)
  simp only [Answer.encodedLength, listEncodingSize, Instance.cutoff, wp, wq, Nat.mul_one] at h ⊢
  omega

private theorem correct (x : Instance) (a : Answer) (h : IsSolution .square x a) :
    IsSolution .strongSquare x (recoverPair (x, a)) := by
  cases a with
  | invalidInstance => exact h
  | signCluster points => simp [IsSolution, checkWith, Variant.usesSigns] at h
  | boundaryViolation p q =>
    have valid : x.valid .square = true := by
      simp only [IsSolution, checkWith, Bool.and_eq_true] at h
      tauto
    simpa only [IsSolution, checkWith, recoverPair, ← opposite_square x valid,
      show x.valid .strongSquare = x.valid .square from rfl] using h
  | complementary p q =>
    simp only [IsSolution, checkWith, Bool.and_eq_true, decide_eq_true_eq, Variant.usesSigns,
      Bool.not_false] at h
    have valid : x.valid .square = true := by tauto
    have pointP : pointValid x p = true := by tauto
    have pointQ : pointValid x q = true := by tauto
    have nearby : near x p q = true := h.1.2
    have wp := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pointP).1
    have wq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp pointQ).1
    have covers := opposite_cluster x valid p q h.2
    have dim := (square_width x valid).1
    simp [recoverPair, IsSolution, checkWith, show x.valid .strongSquare = true from valid,
      cluster_fits x p q wp wq, Variant.usesSigns, dim, pointP, pointQ, near_refl x p, near_refl x q,
      nearby, near_symm nearby, covers]

ptime_encoding pairRecoveryEncoding : Instance × Answer
ptime_compile_compact recoverPair

def strongSquareToSquare : Reduction (problem .strongSquare) (problem .square) :=
  Reduction.ofCompiled id recoverPair ⟨PTime.TM.Certificate.identity Instance.binaryEncoding⟩
    (PairInput.ofCanonical pairRecoveryEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recoverPair_tm_certificate⟩ correct

end TFNP.Tucker
