import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaEnvelope
import Mathlib.Data.Rat.Floor

/-! # The uniform rational mesh on the unit square -/

namespace TFNP.QuadraticKKT.Mesa

abbrev GridAddress (n : Nat) := Fin 2 → Fin (n+1)

def meshSize (n : Nat) : Rat := 1/(n : Rat)

def gridPoint {n : Nat} (i : GridAddress n) : Point :=
  fun axis => ((i axis).val : Rat)/(n : Rat)

def uniformGrid (n : Nat) (gradient : GridAddress n → Point)
    (intercept : GridAddress n → Face → Rat) : Grid (GridAddress n) :=
  ⟨Finset.univ,⟨fun _ => 0,Finset.mem_univ _⟩,fun i => ⟨gridPoint i,gradient i,intercept i⟩⟩

theorem gridPoint_in_box {n : Nat} (pos : 0 < n) (i : GridAddress n) :
    InBox (gridPoint i) := by
  have nPos : (0 : Rat) < n := by exact_mod_cast pos
  intro axis
  have index : (i axis).val ≤ n := Nat.le_of_lt_succ (i axis).isLt
  change 0 ≤ ((i axis).val : Rat)/(n : Rat) ∧ ((i axis).val : Rat)/(n : Rat) ≤ 1
  exact ⟨div_nonneg (Nat.cast_nonneg _) nPos.le,
    (div_le_iff₀ nPos).mpr (by simpa using (show ((i axis).val : Rat) ≤ n by exact_mod_cast index))⟩

theorem gridPoint_gap {n : Nat} (pos : 0 < n) (i j : GridAddress n) (axis : Fin 2) :
    |gridPoint i axis-gridPoint j axis| ≤ meshSize n ∨
      2*meshSize n ≤ |gridPoint i axis-gridPoint j axis| := by
  have nPos : (0 : Rat) < n := by exact_mod_cast pos
  let diff := ((i axis).val : Int)-((j axis).val : Int)
  have scale :
      |gridPoint i axis-gridPoint j axis| = (|diff| : Rat)/(n : Rat) := by
    unfold gridPoint
    rw [← sub_div,abs_div,abs_of_pos nPos]
    simp [diff]
  rw [scale,meshSize]
  have h : |diff| ≤ 1 ∨ 2 ≤ |diff| := by omega
  rcases h with small | large
  · exact Or.inl (div_le_div_of_nonneg_right (by exact_mod_cast small) nPos.le)
  · rw [mul_one_div]
    exact Or.inr (div_le_div_of_nonneg_right (by exact_mod_cast large) nPos.le)

theorem gridPoint_neighbor {n : Nat} (pos : 0 < n) (gradient : GridAddress n → Point)
    (intercept : GridAddress n → Face → Rat) (i : GridAddress n) (axis : Fin 2) (positive : Bool) :
    let grid := uniformGrid n gradient intercept
    (∃ j ∈ grid.cells, (grid.samples i).Adjacent (grid.samples j) (meshSize n) axis positive) ∨
      ∀ x, InBox x → oriented positive (x axis-(grid.samples i).location axis) ≤ 0 := by
  let grid := uniformGrid n gradient intercept
  change (∃ j ∈ grid.cells, (grid.samples i).Adjacent (grid.samples j) (meshSize n) axis positive) ∨ _
  have nPos : (0 : Rat) < n := by exact_mod_cast pos
  have neighbor (idx : Fin (n+1)) (step : (idx.val : Rat)-((i axis).val : Rat) = oriented positive 1) :
      ∃ j ∈ grid.cells, (grid.samples i).Adjacent (grid.samples j) (meshSize n) axis positive := by
    let j := Function.update i axis idx
    refine ⟨j,Finset.mem_univ _,?_⟩
    intro a
    change gridPoint j a-gridPoint i a = _
    by_cases same : a = axis
    · subst a
      unfold gridPoint meshSize
      simp only [j,Function.update_self]
      rw [← sub_div,step]
      cases positive <;> simp [oriented, neg_div]
    · simp [j,gridPoint,same]
  cases positive
  · by_cases bound : 0 < (i axis).val
    · let idx : Fin (n+1) := ⟨(i axis).val-1,by have h := (i axis).isLt; omega⟩
      apply Or.inl (neighbor idx ?_)
      change (((i axis).val-1 : Nat) : Rat) - ((i axis).val : Rat) = -1
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt bound)),Nat.cast_one]
      ring
    · right
      intro x inside
      change -(x axis-gridPoint i axis) ≤ 0
      have zero : (i axis).val = 0 := by omega
      simp only [gridPoint,zero,Nat.cast_zero,zero_div,sub_zero]
      linarith only [(inside axis).1]
  · by_cases bound : (i axis).val < n
    · let idx : Fin (n+1) := ⟨(i axis).val+1,by omega⟩
      apply Or.inl (neighbor idx ?_)
      change (((i axis).val+1 : Nat) : Rat) - ((i axis).val : Rat) = 1
      push_cast
      ring
    · right
      intro x inside
      change x axis-gridPoint i axis ≤ 0
      have last : (i axis).val = n := by have h := (i axis).isLt; omega
      simp only [gridPoint,last, div_self nPos.ne']
      linarith only [(inside axis).2]

theorem uniformGrid_regular (n : Nat) (pos : 0 < n) (gradient : GridAddress n → Point)
    (intercept : GridAddress n → Face → Rat)
    (gradientSmall : ∀ i axis, |gradient i axis| ≤ 1/100)
    (interceptBounds : ∀ i face, 2/5 ≤ intercept i face ∧ intercept i face ≤ 3/5)
    (compatibility : ∀ i j, distanceLE (gridPoint i) (gridPoint j) (meshSize n) →
      ((uniformGrid n gradient intercept).samples i).Compatible
        ((uniformGrid n gradient intercept).samples j) (meshSize n)) :
    (uniformGrid n gradient intercept).Regular (meshSize n) :=
  ⟨fun i _ => gridPoint_in_box pos i,fun i _ => gradientSmall i,fun i _ => interceptBounds i,
    fun i j _ _ => gridPoint_gap pos i j,fun i j _ _ => compatibility i j,
    fun i _ => gridPoint_neighbor pos gradient intercept i⟩

theorem gridPoint_exists_near {n : Nat} (pos : 0 < n) (x : Point) (inside : InBox x) :
    ∃ i : GridAddress n, distanceLE x (gridPoint i) (meshSize n/2) := by
  let rounded (axis : Fin 2) := ⌊(n : Rat)*x axis+1/2⌋
  have nPos : (0 : Rat) < n := by exact_mod_cast pos
  have nonneg (axis : Fin 2) : 0 ≤ rounded axis :=
    Int.le_floor.mpr (by have h := mul_nonneg nPos.le (inside axis).1; linarith only [h])
  have upper (axis : Fin 2) : rounded axis ≤ (n : Int) := by
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    have le := mul_le_mul_of_nonneg_left (inside axis).2 nPos.le
    push_cast
    linarith only [le]
  let i : GridAddress n := fun axis =>
    ⟨(rounded axis).toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr (upper axis))⟩
  refine ⟨i, ?_⟩
  intro axis
  have floorLo := Int.floor_le ((n : Rat)*x axis+1/2)
  have floorHi := Int.lt_floor_add_one ((n : Rat)*x axis+1/2)
  have natToRat : ((rounded axis).toNat : Rat) = (rounded axis : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg (nonneg axis)
  change |x axis-((rounded axis).toNat : Rat)/(n : Rat)| ≤ (1/(n : Rat))/2
  rw [natToRat]
  have eq : x axis-(rounded axis : Rat)/(n : Rat) =
      ((n : Rat)*x axis-(rounded axis : Rat))/(n : Rat) := by
    field_simp
  rw [eq,abs_div,abs_of_pos nPos]
  have bound : |(n : Rat)*x axis-(rounded axis : Rat)| ≤ 1/2 := by
    change (rounded axis : Rat) ≤ (n : Rat)*x axis+1/2 at floorLo
    change (n : Rat)*x axis+1/2 < (rounded axis : Rat)+1 at floorHi
    exact abs_le.mpr ⟨by linarith only [floorLo],by linarith only [floorHi]⟩
  calc
    _ ≤ (1/2)/(n : Rat) := div_le_div_of_nonneg_right bound nPos.le
    _ = _ := by ring

end TFNP.QuadraticKKT.Mesa
