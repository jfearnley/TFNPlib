import TFNP.Problems.Tucker

/-!
# ND-StrongTucker

Strong Tucker restricted to at least two axes with eight positions on each axis.
These are the zero-based coordinates `0` through `7`. An answer gives a
sign-covering cluster, an antipodality violation, or an invalid instance.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Definition 3 and Theorem 4.3 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP.NDStrongTucker

open PTime.Encoding

abbrev Instance := Tucker.Instance
abbrev Answer := Tucker.Answer

def eightPositions (x : Instance) : Bool := x.bounds.all fun bound => bound == 7

def validShape (x : Instance) : Bool := 2 ≤ x.bounds.length && eightPositions x

def valid (x : Instance) : Bool := validShape x && x.valid .strong

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !valid x
  | (x, answer) => validShape x && Tucker.checkWith .strong (x, answer)

def IsSolution (x : Instance) (answer : Answer) : Prop := check (x, answer) = true

private theorem answer_length (x : Instance) (answer : Answer) (solution : IsSolution x answer) :
    (Tucker.Answer.binaryEncoding.encode answer).length ≤
      (PTime.TM.PolynomialBound.mk 16 2).eval (Tucker.Instance.binaryEncoding.encode x).length := by
  cases answer with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, PTime.TM.PolynomialBound.eval, pow_two]
    have positive : 0 < ((Tucker.Instance.binaryEncoding.encode x).length + 1) ^ 2 := by positivity
    rw [pow_two] at positive
    omega
  | boundaryViolation p q => exact (Tucker.problem .strong).answer_length_le x _ (Bool.and_eq_true_iff.mp solution).2
  | complementary p q => exact (Tucker.problem .strong).answer_length_le x _ (Bool.and_eq_true_iff.mp solution).2
  | signCluster points => exact (Tucker.problem .strong).answer_length_le x _ (Bool.and_eq_true_iff.mp solution).2

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Tucker.Instance.binaryEncoding
  answerEncoding := Tucker.Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨16, 2⟩
  answer_length_le := answer_length

end TFNP.NDStrongTucker
