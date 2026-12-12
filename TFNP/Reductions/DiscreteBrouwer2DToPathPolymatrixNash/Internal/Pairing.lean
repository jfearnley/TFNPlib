import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.JointStrategy
import TFNP.Data.Polymatrix.BimatrixTable
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Every joined path equilibrium marginalizes to a caterpillar equilibrium -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar

open Polymatrix
open scoped BigOperators

abbrev Action := Fin 20

def jointIndex : Action × Action ≃ Fin 400 := finProdFinEquiv

def distribution (p : Profile) (i : Nat) (a : Action × Action) : Rat :=
  p.toRat i (jointIndex a)

def spine (p : Profile) (i : Nat) : Action → Rat :=
  firstMarginal (distribution p i)

def leaf (p : Profile) (i : Nat) : Action → Rat :=
  secondMarginal (distribution p i)

theorem sum_range_eq_sum_fin (n : Nat) (f : Nat → Rat) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.range_succ, ih, Fin.sum_univ_castSucc]

theorem marginal_mass (p : Profile) (links : Data) (mixed : (join links).MixedProfile p.toRat)
    (i : Nat) (inside : i < (join links).actions.length) :
    (∀ a, 0 ≤ spine p i a) ∧ (∀ a, 0 ≤ leaf p i a) ∧
      (∑ a, spine p i a = 1) ∧ (∑ a, leaf p i a = 1) := by
  obtain ⟨nonneg, mass⟩ := mixed i inside
  rw [join_actionCount links i inside] at nonneg mass
  rw [sum_range_eq_sum_fin] at mass
  have jointMass : ∑ a, distribution p i a = 1 := by
    unfold distribution
    exact (jointIndex.sum_comp (fun a : Fin 400 => p.toRat i a.val)).trans mass
  exact ⟨fun a => Finset.sum_nonneg (fun b _ => nonneg _ (jointIndex (a, b)).isLt),
    fun b => Finset.sum_nonneg (fun a _ => nonneg _ (jointIndex (a, b)).isLt),
    (firstMarginal_sum _).trans jointMass, (secondMarginal_sum _).trans jointMass⟩

def expected (m : PayoffMatrix) (own : Action) (prob : Action → Rat) : Rat :=
  ∑ b, prob b * (m.entry own b).toRat

theorem jointIndex_div (a : Action × Action) : (jointIndex a).val / 20 = a.1.val := by
  have e := (jointIndex.symm_apply_apply a)
  exact congrArg (fun b : Action × Action => b.1.val) e

theorem jointIndex_mod (a : Action × Action) : (jointIndex a).val % 20 = a.2.val := by
  have e := (jointIndex.symm_apply_apply a)
  exact congrArg (fun b : Action × Action => b.2.val) e

private theorem expected_joinLeft (link : Link) (p : Profile) (i : Nat) (a : Action × Action) :
    (matrix 400 400 (joinedLeft link)).expected (jointIndex a) 400 (p.toRat i) =
      expected link.spine.left a.1 (spine p i) + expected link.branch.left a.2 (spine p i) := by
  rw [PayoffMatrix.expected, sum_range_eq_sum_fin, ← jointIndex.sum_comp]
  have term (b : Action × Action) :
      (PayoffMatrix.entry (matrix 400 400 (joinedLeft link)) (jointIndex a) (jointIndex b)).toRat =
        (link.spine.left.entry a.1 b.1).toRat + (link.branch.left.entry a.2 b.1).toRat := by
    rw [matrix, table_entry _ _ _ _ _ (by simp)
      (by simp)]
    simp only [List.getElem_range, joinedLeft, addPayoffs_toRat, jointIndex_div, jointIndex_mod]
  simp_rw [term, mul_add, Finset.sum_add_distrib]
  simp only [expected, spine, firstMarginal, distribution, Fintype.sum_prod_type, Finset.sum_mul]

private theorem expected_joinRight (link : Link) (p : Profile) (i : Nat) (a : Action × Action) :
    (matrix 400 400 (joinedRight link)).expected (jointIndex a) 400 (p.toRat i) =
      expected link.spine.right a.1 (spine p i) + expected link.branch.right a.1 (leaf p i) := by
  rw [PayoffMatrix.expected, sum_range_eq_sum_fin, ← jointIndex.sum_comp]
  have term (b : Action × Action) :
      (PayoffMatrix.entry (matrix 400 400 (joinedRight link)) (jointIndex a) (jointIndex b)).toRat =
        (link.spine.right.entry a.1 b.1).toRat + (link.branch.right.entry a.1 b.2).toRat := by
    rw [matrix, table_entry _ _ _ _ _ (by simp)
      (by simp)]
    simp only [List.getElem_range, joinedRight, addPayoffs_toRat, jointIndex_div, jointIndex_mod]
  simp_rw [term]
  simpa only [distribution, spine, leaf, expected] using
    (sum_jointPayoff (distribution p i)
      (fun b : Action => (link.spine.right.entry a.1 b).toRat)
      (fun b : Action => (link.branch.right.entry a.1 b).toRat))

def spineContribution (link : Link) (p : Profile) (edge i : Nat) (a : Action) : Rat :=
  if i = edge then expected link.spine.left a (spine p (edge+1))
  else if i = edge+1 then
    expected link.spine.right a (spine p edge) + expected link.branch.right a (leaf p edge)
  else 0

def leafContribution (link : Link) (p : Profile) (edge i : Nat) (a : Action) : Rat :=
  if i = edge then expected link.branch.left a (spine p (edge+1)) else 0

def spineScore (links : Data) (p : Profile) (i : Nat) (a : Action) : Rat :=
  ((List.range links.length).map fun edge =>
    spineContribution (links[edge]?.getD default) p edge i a).sum

def leafScore (links : Data) (p : Profile) (i : Nat) (a : Action) : Rat :=
  ((List.range links.length).map fun edge =>
    leafContribution (links[edge]?.getD default) p edge i a).sum

theorem joined_score (links : Data) (p : Profile) (i : Nat) (a : Action × Action) :
    (join links).actionPayoff p.toRat i (jointIndex a) =
      spineScore links p i a.1 + leafScore links p i a.2 := by
  have edgeScore (k : Nat) (hk : k ∈ List.range links.length) :
      (joinEdge (links[k]?.getD default, k)).actionPayoff (join links) p.toRat i (jointIndex a) =
        spineContribution (links[k]?.getD default) p k i a.1 +
          leafContribution (links[k]?.getD default) p k i a.2 := by
    have bound := List.mem_range.mp hk
    have leftIn : k < (join links).actions.length := by simp; omega
    have rightIn : k + 1 < (join links).actions.length := by simp; omega
    simp only [joinEdge, Edge.actionPayoff, beq_iff_eq, join_actionCount links _ leftIn,
      join_actionCount links _ rightIn, spineContribution, leafContribution]
    split
    · simp only [expected_joinLeft]
    · simp only [add_zero, expected_joinRight]
  unfold Game.actionPayoff spineScore leafScore
  change (((List.range links.length).map fun k => joinEdge (links[k]?.getD default, k)).map
    (fun e => e.actionPayoff (join links) p.toRat i (jointIndex a))).sum = _
  rw [List.map_map, ← List.sum_map_add]
  congr 1
  exact List.map_congr_left edgeScore

/-- Any accepted solution of the path game induces best responses in both
components of every group. This uses nothing about the correlations of
the path player's mixed action. -/
theorem joined_bestResponses (links : Data) (p : Profile)
    (solution : (PathPolymatrixNash.problem 400).IsSolution (joinInstance links) p)
    (i : Nat) (inside : i < (join links).actions.length) :
    (∀ a a', 0 < spine p i a → spineScore links p i a' ≤ spineScore links p i a) ∧
      (∀ b b', 0 < leaf p i b → leafScore links p i b' ≤ leafScore links p i b) := by
  obtain ⟨_, _, support⟩ := (PathPolymatrixNash.isSolution_iff 400 (joinInstance links) p).mp solution
  apply marginalBestResponses
  intro a b active
  have inRange (r : Action × Action) : (jointIndex r).val < (join links).actionCount i := by
    rw [join_actionCount links i inside]
    exact (jointIndex r).isLt
  have best := sub_nonpos.mp (support i inside (jointIndex a) (inRange a) (jointIndex b) (inRange b) active)
  simpa only [joinInstance, joined_score] using best

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
