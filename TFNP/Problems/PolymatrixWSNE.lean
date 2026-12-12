import TFNP.Core.Branch
import TFNP.Data.Polymatrix.Profiles
import TFNP.Problems.PolymatrixWSNE.Budget

/-!
# Additive well-supported equilibrium in a finite polymatrix game

Instances are normalized rational games. An answer gives a rational
distribution for every player and checks each supported action against
all alternatives. Each coordinate must fit within the specified bit budget.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Definition 5 and §4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PolymatrixWSNE

open PTime.Encoding PTime.TM Polymatrix

def WellFormed (g : Game) : Prop := g.valid = true ∧ g.Normalized

abbrev Instance := {g : Game // WellFormed g}
abbrev Answer := Profile

@[instance_reducible] def instanceEncodingFor (admissible : Game → Prop) :
    BinaryEncoding {g : Game // admissible g} :=
  restrictedEncoding Game.binaryEncoding admissible

@[instance_reducible] def instanceEncoding : BinaryEncoding Instance :=
  instanceEncodingFor WellFormed

def checkBudget (g : Game) (answer : Answer) : Bool :=
  let cap := g.profileCutoff
  answer.all fun row => row.all fun q => q.encodedLength ≤ cap

def checkCanonical (ε : Rational) (g : Game) (answer : Answer) : Bool :=
  checkBudget g answer && checkSupportedProfile ε g answer

def check (ε : Rational) (g : Game) (answer : Answer) : Bool :=
  checkCanonical ε.normalize g answer

def IsSolution (ε : Rational) (g : Instance) (answer : Answer) : Prop := check ε g.val answer = true

/-- The per-coordinate budget bounds the entire encoded mixed profile. -/
theorem probabilityProfileSize_le_of_budget (g : Game) (answer : Profile)
    (budget : checkBudget g answer = true) (mixed : checkMixedProfile g answer = true) :
    probabilityProfileSize answer ≤ (profileCutoffCoefficient + 8) * (g.encodedSize + 1)^42 := by
  simp only [checkBudget, List.all_eq_true, decide_eq_true_eq] at budget
  obtain ⟨dims, rows⟩ := checkMixedProfile_dimensions g answer mixed
  let n := g.encodedSize + 1
  have n1 : 1 ≤ n := by simp [n]
  have n40 := Nat.one_le_pow 40 n n1
  have n41 := Nat.one_le_pow 41 n n1
  have n42 := Nat.one_le_pow 42 n n1
  have width : answer.length ≤ n := dims.trans_le (g.players_le_size.trans (Nat.le_succ _))
  have cap : g.profileCutoff = profileCutoffCoefficient * n^40 := g.profileCutoff_eq
  have rowSize (row : List Rational) (member : row ∈ answer) :
      probabilityRowSize row ≤ (profileCutoffCoefficient + 4) * n^41 := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    have count : row.length ≤ n := by
      rw [← eq, rows i hi]
      exact (g.actionCount_le_size i).trans (Nat.le_succ _)
    have length := listSize_le Rational.encodedLength row g.profileCutoff (budget row member)
    change probabilityRowSize row ≤ 1 + row.length * (3 + g.profileCutoff) at length
    have value : 3 + g.profileCutoff ≤ (profileCutoffCoefficient + 3) * n^40 := by
      rw [cap, Nat.add_mul]
      omega
    have product := Nat.mul_le_mul count value
    rw [show n * ((profileCutoffCoefficient + 3) * n^40) = (profileCutoffCoefficient + 3) * n^41 by ring,
      Nat.add_mul] at product
    rw [Nat.add_mul]
    omega
  have length := listSize_le probabilityRowSize answer ((profileCutoffCoefficient + 4) * n^41) rowSize
  change probabilityProfileSize answer ≤ 1 + answer.length * (3 + (profileCutoffCoefficient + 4) * n^41) at length
  have value : 3 + (profileCutoffCoefficient + 4) * n^41 ≤ (profileCutoffCoefficient + 7) * n^41 := by
    simp only [Nat.add_mul]
    omega
  have product := Nat.mul_le_mul width value
  rw [show n * ((profileCutoffCoefficient + 7) * n^41) = (profileCutoffCoefficient + 7) * n^42 by ring,
    Nat.add_mul profileCutoffCoefficient 7] at product
  change probabilityProfileSize answer ≤ (profileCutoffCoefficient + 8) * n^42
  rw [Nat.add_mul]
  omega

private theorem answer_length {admissible : Game → Prop} (ε : Rational)
    (g : {g : Game // admissible g}) (answer : Answer) (solution : check ε g.val answer = true) :
    (probabilityProfileEncoding.encode answer).length ≤
      (PolynomialBound.mk (profileCutoffCoefficient + 8) 42).eval
        ((instanceEncodingFor admissible).encode g).length := by
  simp only [check, checkCanonical, checkSupportedProfile, Bool.and_eq_true] at solution
  change (probabilityProfileEncoding.encode answer).length ≤
    (profileCutoffCoefficient + 8) * ((Game.binaryEncoding.encode g.val).length + 1)^42
  rw [← probabilityProfileSize_eq, ← Game.encodedSize_eq]
  exact probabilityProfileSize_le_of_budget g.val answer solution.1 solution.2.1

/-- Use the fixed-tolerance verifier on any restriction of the game type. -/
def problemFor (admissible : Game → Prop) (ε : Rational) : Problem where
  Instance := {g : Game // admissible g}
  Answer := Answer
  encoding := instanceEncodingFor admissible
  answerEncoding := probabilityProfileEncoding
  IsSolution g p := check ε g.val p = true
  answerBound := ⟨profileCutoffCoefficient + 8, 42⟩
  answer_length_le := answer_length ε

def problem (ε : Rational) : Problem := problemFor WellFormed ε

end TFNP.PolymatrixWSNE
