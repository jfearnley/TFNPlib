import TFNP.Problems.Tucker.Verifier

/-! # Two-dimensional Tucker is a special case of Tucker -/

namespace TFNP.Tucker

open PTime.Encoding PTime.TM

private def recoverSquareAnswer (input : Instance × Answer) : Answer :=
  if input.1.valid .square then input.2 else .invalidInstance

private theorem gridToSquareAnswer (x : Instance) (a : Answer) (good : IsSolution .grid x a) :
    IsSolution .square x (recoverSquareAnswer (x, a)) := by
  by_cases valid : x.valid .square = true
  · have grid : x.valid .grid = true := by
      simp only [Instance.valid, Variant.usesSquare, Bool.not_false, Bool.true_or, Bool.and_true,
        Bool.not_true, Bool.false_or, Bool.and_eq_true] at valid ⊢
      tauto
    have same : checkWith .square (x, a) = checkWith .grid (x, a) := by
      cases a <;> simp only [checkWith, valid, grid, Variant.usesSigns, oppositeLabels] <;> rfl
    simp only [recoverSquareAnswer, valid, ↓reduceIte, IsSolution, same]
    exact good
  · simp [recoverSquareAnswer, IsSolution, checkWith, valid]

ptime_compile_compact recoverSquareAnswer

def squareToGrid : Reduction (problem .square) (problem .grid) :=
  Reduction.ofCompiled id recoverSquareAnswer ⟨Certificate.identity Instance.binaryEncoding⟩
    (PairInput.ofCanonical checkInputEncoding (by
      intro x a
      change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recoverSquareAnswer_tm_certificate⟩ gridToSquareAnswer

end TFNP.Tucker
