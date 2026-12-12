import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaProbeSelection
import Mathlib.Data.Rat.Floor

/-!
# Shifted probes on each parity subgrid

In grid units, centers of a fixed parity are two units apart. Five
small shifts give five distinct transition bands between consecutive
centers. A coordinate can encounter at most one band. At the top
edge the shifted input is capped inside the last address cell.
-/

namespace TFNP.QuadraticKKT.Mesa

def parityBit (positive : Bool) : Nat := if positive then 1 else 0

def probeShift (j : Probe) : Rat := ((j.val+1 : Nat) : Rat)/32

noncomputable def shiftedAddress (count : Nat) (parity : Bool) (j : Probe) (u : Rat) : Rat :=
  min (2*(count : Rat)-1/16) (u+1-(parityBit parity : Rat)+probeShift j)

noncomputable def probeBucket (count : Nat) (parity : Bool) (j : Probe) (u : Rat) : Nat :=
  (⌊shiftedAddress count parity j u/2⌋ : Int).toNat

noncomputable def probeFraction (count : Nat) (parity : Bool) (j : Probe) (u : Rat) : Rat :=
  shiftedAddress count parity j u/2 - (probeBucket count parity j u : Rat)

noncomputable def ProbeSafe (count : Nat) (parity : Bool) (j : Probe) (u : Rat) : Prop :=
  1/512 ≤ probeFraction count parity j u ∧ probeFraction count parity j u ≤ 1-1/512

theorem probeShift_range (j : Probe) : 1/32 ≤ probeShift j ∧ probeShift j ≤ 5/32 := by
  have lo : (1 : Rat) ≤ j.val+1 := by have := Nat.cast_nonneg (α := Rat) j.val; linarith
  have upper : (j.val : Rat)+1 ≤ 5 := by exact_mod_cast j.isLt
  simp only [probeShift,Nat.cast_add,Nat.cast_one]
  exact ⟨by linarith only [lo],by linarith only [upper]⟩

private theorem shift_diff_small (a b : Probe) : |probeShift a-probeShift b| ≤ 1/8 := by
  obtain ⟨aLo,aHi⟩ := probeShift_range a
  obtain ⟨bLo,bHi⟩ := probeShift_range b
  exact abs_le.mpr ⟨by linarith only [aLo,bHi],by linarith only [aHi,bLo]⟩

private theorem shift_diff_large (a b : Probe) (distinct : a ≠ b) : 1/32 ≤ |probeShift a-probeShift b| := by
  have ne : a.val ≠ b.val := fun h => distinct (Fin.ext h)
  rcases lt_or_gt_of_ne ne with lt | gt
  · have lower : (a.val : Rat)+1 ≤ b.val := by exact_mod_cast lt
    have neg : probeShift a-probeShift b ≤ 0 := by
      simp only [probeShift,Nat.cast_add,Nat.cast_one]
      linarith only [lower]
    rw [abs_of_nonpos neg]
    simp only [probeShift,Nat.cast_add,Nat.cast_one]
    linarith only [lower]
  · have lower : (b.val : Rat)+1 ≤ a.val := by exact_mod_cast gt
    have pos : 0 ≤ probeShift a-probeShift b := by
      simp only [probeShift,Nat.cast_add,Nat.cast_one]
      linarith only [lower]
    rw [abs_of_nonneg pos]
    simp only [probeShift,Nat.cast_add,Nat.cast_one]
    linarith only [lower]

theorem shiftedAddress_range (count : Nat) (countPos : 0 < count) (parity : Bool) (j : Probe)
    (u : Rat) (u0 : 0 ≤ u) :
    0 ≤ shiftedAddress count parity j u ∧ shiftedAddress count parity j u < 2*(count : Rat) := by
  have countOne : (1 : Rat) ≤ count := by exact_mod_cast countPos
  have lo := (probeShift_range j).1
  unfold shiftedAddress
  have parityBound : (parityBit parity : Rat) ≤ 1 := by cases parity <;> norm_num [parityBit]
  exact ⟨le_min (by linarith only [countOne]) (by linarith only [u0,lo,parityBound]),
    (min_le_left ..).trans_lt (by linarith only)⟩

theorem probeBucket_fits (count : Nat) (countPos : 0 < count) (parity : Bool) (j : Probe) (u : Rat) (u0 : 0 ≤ u) :
    probeBucket count parity j u < count := by
  have upper := (shiftedAddress_range count countPos parity j u u0).2
  have h : ⌊shiftedAddress count parity j u/2⌋ < (count : Int) := Int.floor_lt.mpr (by push_cast; linarith)
  unfold probeBucket
  omega

theorem probeFraction_range (count : Nat) (countPos : 0 < count) (parity : Bool) (j : Probe) (u : Rat) (u0 : 0 ≤ u) :
    0 ≤ probeFraction count parity j u ∧ probeFraction count parity j u < 1 := by
  let t := shiftedAddress count parity j u/2
  have nonneg : 0 ≤ ⌊t⌋ := Int.le_floor.mpr (by have := (shiftedAddress_range count countPos parity j u u0).1; dsimp only [t]; linarith)
  have cast : ((probeBucket count parity j u : Nat) : Rat) = ((⌊t⌋ : Int) : Rat) := by
    exact_mod_cast Int.toNat_of_nonneg nonneg
  change 0 ≤ t-(probeBucket count parity j u : Rat) ∧ t-(probeBucket count parity j u : Rat) < 1
  rw [cast]
  exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith only [Int.lt_floor_add_one t]⟩

private theorem bucket_from_interval (count : Nat) (parity : Bool) (j : Probe) (u : Rat)
    (k : Nat) (lo : 2*(k : Rat) ≤ shiftedAddress count parity j u)
    (hi : shiftedAddress count parity j u < 2*(k : Rat)+2) :
    probeBucket count parity j u = k := by
  have floor : ⌊shiftedAddress count parity j u/2⌋ = (k : Int) :=
    Int.floor_eq_iff.mpr (by push_cast; exact ⟨by linarith only [lo],by linarith only [hi]⟩)
  simp [probeBucket,floor]

theorem nearCenter_probe (count : Nat) (parity : Bool) (j : Probe) (u : Rat) (k : Nat) (fits : k < count)
    (near : |u-(2*(k : Rat)+(parityBit parity : Rat))| ≤ 3/4) :
    probeBucket count parity j u = k ∧ ProbeSafe count parity j u := by
  have bound : (k : Rat)+1 ≤ count := by exact_mod_cast fits
  obtain ⟨lo,hi⟩ := abs_le.mp near
  obtain ⟨shiftLo,shiftHi⟩ := probeShift_range j
  have lower : 2*(k : Rat)+1/256 ≤ shiftedAddress count parity j u := by
    unfold shiftedAddress
    exact le_min (by linarith only [bound]) (by linarith only [lo,shiftLo])
  have upper : shiftedAddress count parity j u ≤ 2*(k : Rat)+2-1/256 := by
    unfold shiftedAddress
    exact (min_le_right ..).trans (by linarith only [hi,shiftHi])
  have eq := bucket_from_interval count parity j u k (by linarith only [lower]) (by linarith only [upper])
  refine ⟨eq,?_⟩
  unfold ProbeSafe probeFraction
  rw [eq]
  exact ⟨by linarith only [lower],by linarith only [upper]⟩

private theorem capped_probe_safe (count : Nat) (countPos : 0 < count) (parity : Bool) (j : Probe)
    (u : Rat) (cap : 2*(count : Rat)-1/16 ≤ u+1-(parityBit parity : Rat)+probeShift j) :
    ProbeSafe count parity j u := by
  have eq : shiftedAddress count parity j u = 2*(count : Rat)-1/16 := min_eq_left cap
  have cast : ((count-1 : Nat) : Rat) = (count : Rat)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_one]
  have bucket := bucket_from_interval count parity j u (count-1)
    (by rw [cast,eq]; linarith only) (by rw [cast,eq]; linarith only)
  unfold ProbeSafe probeFraction
  rw [bucket,cast,eq]
  constructor <;> linarith only

private theorem unsafe_probe_near_boundary (count : Nat) (countPos : 0 < count)
    (parity : Bool) (j : Probe) (u : Rat) (u0 : 0 ≤ u)
    (bad : ¬ ProbeSafe count parity j u) :
    ∃ k : Int, |shiftedAddress count parity j u-2*(k : Rat)| ≤ 1/256 := by
  let k := probeBucket count parity j u
  have range := probeFraction_range count countPos parity j u u0
  by_cases left : probeFraction count parity j u < 1/512
  · refine ⟨(k : Int),?_⟩
    dsimp only [probeFraction] at left range
    push_cast
    exact abs_le.mpr ⟨by linarith only [range.1],by linarith only [left]⟩
  · have right : 1-1/512 < probeFraction count parity j u := by
      exact lt_of_not_ge (fun h => bad ⟨le_of_not_gt left,h⟩)
    refine ⟨(k : Int)+1,?_⟩
    dsimp only [probeFraction] at right range
    push_cast
    exact abs_le.mpr ⟨by linarith only [right],by linarith only [range.2]⟩

theorem unsafeProbe_unique (count : Nat) (countPos : 0 < count)
    (parity : Bool) (u : Rat) (u0 : 0 ≤ u) (a b : Probe)
    (badA : ¬ ProbeSafe count parity a u) (badB : ¬ ProbeSafe count parity b u) : a = b := by
  have noCap (j : Probe) (bad : ¬ ProbeSafe count parity j u) :
      shiftedAddress count parity j u = u+1-(parityBit parity : Rat)+probeShift j := by
    apply min_eq_right
    by_contra! h
    exact bad (capped_probe_safe count countPos parity j u h.le)
  obtain ⟨i,nearA⟩ := unsafe_probe_near_boundary count countPos parity a u u0 badA
  obtain ⟨j,nearB⟩ := unsafe_probe_near_boundary count countPos parity b u u0 badB
  rw [noCap a badA] at nearA
  rw [noCap b badB] at nearB
  obtain ⟨aLo,aHi⟩ := abs_le.mp nearA
  obtain ⟨bLo,bHi⟩ := abs_le.mp nearB
  obtain ⟨dLo,dHi⟩ := abs_le.mp (shift_diff_small a b)
  have same : i = j := by
    by_contra different
    rcases lt_or_gt_of_ne different with smaller | larger
    · have gap : (i : Rat)+1 ≤ j := by exact_mod_cast smaller
      linarith only [gap,aHi,bLo,dLo]
    · have gap : (j : Rat)+1 ≤ i := by exact_mod_cast larger
      linarith only [gap,aLo,bHi,dHi]
  subst j
  by_contra different
  have low := shift_diff_large a b different
  have high : |probeShift a-probeShift b| ≤ 1/128 :=
    abs_le.mpr ⟨by linarith only [aLo,bHi],by linarith only [aHi,bLo]⟩
  linarith only [low,high]

theorem safeProbes_count (count : Nat) (countPos : 0 < count) (parityX parityY : Bool) (u v : Rat)
    (u0 : 0 ≤ u) (v0 : 0 ≤ v) :
    ∃ good : Finset Probe, 3 ≤ good.card ∧
      ∀ j ∈ good, ProbeSafe count parityX j u ∧ ProbeSafe count parityY j v := by
  classical
  let bad (parity : Bool) (x : Rat) : Finset Probe :=
    Finset.univ.filter fun j => ¬ ProbeSafe count parity j x
  have few (parity : Bool) (x : Rat) (x0 : 0 ≤ x) : (bad parity x).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ma b mb
    exact unsafeProbe_unique count countPos parity x x0 a b
      (Finset.mem_filter.mp ma).2 (Finset.mem_filter.mp mb).2
  let fail := bad parityX u ∪ bad parityY v
  let good := Finset.univ \ fail
  have cardFail : fail.card ≤ 2 := by
    have h := Finset.card_union_le (bad parityX u) (bad parityY v)
    change fail.card ≤ (bad parityX u).card+(bad parityY v).card at h
    have a := few parityX u u0
    have b := few parityY v v0
    change fail.card ≤ 2
    omega
  have countAll := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ fail)
  rw [Finset.card_univ,Fintype.card_fin] at countAll
  refine ⟨good,?_ ,?_⟩
  · change 3 ≤ (Finset.univ \ fail).card
    omega
  · intro j member
    have m := (Finset.mem_sdiff.mp member).2
    exact ⟨by
      by_contra missing
      exact m (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,missing⟩)),
      by
      by_contra missing
      exact m (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,missing⟩))⟩

end TFNP.QuadraticKKT.Mesa
