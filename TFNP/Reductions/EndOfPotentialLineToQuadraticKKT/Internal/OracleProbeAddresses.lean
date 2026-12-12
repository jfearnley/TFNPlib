import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePlaneEncoding
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityEnvelope

/-! # Grid locations decoded by the parity probes -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa

def MesaOracle.count (o : MesaOracle) : Nat := 2^o.addressWidth.length

def MesaOracle.oddAt (o : MesaOracle) (axis : Fin 2) : Bool :=
  if axis = 0 then o.xOdd else o.yOdd

noncomputable def MesaOracle.bucket (o : MesaOracle) (p : Point) (probe : Probe) (axis : Fin 2) : Nat :=
  probeBucket o.count (o.oddAt axis) probe ((o.scale.intervals : Rat)*p axis)

noncomputable def MesaOracle.ProbeReliable (o : MesaOracle) (p : Point) (probe : Probe) : Prop :=
  ∀ axis, ProbeSafe o.count (o.oddAt axis) probe ((o.scale.intervals : Rat)*p axis)

theorem mesaOracle_count_pos (o : MesaOracle) : 0 < o.count := Nat.two_pow_pos _

theorem mesaOracle_bucket_fits (o : MesaOracle) (p : Point) (inside : InBox p) (j : Probe) (axis : Fin 2) :
    o.bucket p j axis < o.count :=
  probeBucket_fits _ (mesaOracle_count_pos o) _ _ _ (mul_nonneg (Nat.cast_nonneg _) (inside axis).1)

noncomputable def MesaOracle.probeCenter (o : MesaOracle) (p : Point) (inside : InBox p) (j : Probe) :
    GridAddress o.scale.intervals := fun axis =>
  ⟨2*o.bucket p j axis+parityBit (o.oddAt axis),by
    have fits := mesaOracle_bucket_fits o p inside j axis
    rw [mesaScale_intervals]
    change 2*o.bucket p j axis+parityBit (o.oddAt axis) < 2*o.count-1+1
    have bit : parityBit (o.oddAt axis) ≤ 1 := by simp only [parityBit]; split <;> decide
    omega⟩

private theorem axisCases (axis : Fin 2) : axis = 0 ∨ axis = 1 := by
  have fits := axis.isLt
  rcases (show axis.val = 0 ∨ axis.val = 1 by omega) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem probeCenter_parity (o : MesaOracle) (p : Point) (inside : InBox p) (j : Probe) :
    addressedParity (o.probeCenter p inside j) = (o.xOdd,o.yOdd) := by
  have parity (k : Nat) (flag : Bool) : ((2*k+parityBit flag) % 2 == 1) = flag := by
    cases flag
    · rw [show (2*k+parityBit false) % 2 = 0 by simp only [parityBit,Bool.false_eq_true,↓reduceIte]; omega]
      rfl
    · rw [show (2*k+parityBit true) % 2 = 1 by simp only [parityBit,↓reduceIte]; omega]
      rfl
  exact Prod.ext (parity ..) (parity ..)

theorem reliableProbes_count (o : MesaOracle) (p : Point) (inside : InBox p) :
    ∃ good : Finset Probe, 3 ≤ good.card ∧ ∀ j ∈ good, o.ProbeReliable p j := by
  obtain ⟨good,count,reliable⟩ := safeProbes_count o.count (mesaOracle_count_pos o) o.xOdd o.yOdd
    ((o.scale.intervals : Rat)*p 0) ((o.scale.intervals : Rat)*p 1)
    (mul_nonneg (Nat.cast_nonneg _) (inside 0).1) (mul_nonneg (Nat.cast_nonneg _) (inside 1).1)
  refine ⟨good,count,?_⟩
  intro j member axis
  rcases axisCases axis with rfl | rfl
  · exact (reliable j member).1
  · exact (reliable j member).2

private theorem axisParity (o : MesaOracle) (i : GridAddress o.scale.intervals)
    (parity : addressedParity i = (o.xOdd,o.yOdd)) (axis : Fin 2) :
    (i axis).val%2 = parityBit (o.oddAt axis) := by
  have eq : ((i axis).val%2 == 1) = o.oddAt axis := by
    rcases axisCases axis with rfl | rfl
    · exact congrArg Prod.fst parity
    · exact congrArg Prod.snd parity
  generalize h : o.oddAt axis = b at eq ⊢
  cases b
  · simp only [parityBit,Bool.false_eq_true,↓reduceIte,beq_eq_false_iff_ne] at eq ⊢
    omega
  · simpa only [parityBit,↓reduceIte,beq_iff_eq] using eq

/-- A center within three quarters of a grid interval is selected by
every probe of its sector, and all of those probes are safe. -/
theorem probeCenter_near (o : MesaOracle) (p : Point) (inside : InBox p)
    (i : GridAddress o.scale.intervals) (parity : addressedParity i = (o.xOdd,o.yOdd))
    (near : distanceLE p (gridPoint i) (3*meshSize o.scale.intervals/4)) (j : Probe) :
    o.probeCenter p inside j = i ∧ o.ProbeReliable p j := by
  have nPos : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have axis (axis : Fin 2) :
      2*o.bucket p j axis+parityBit (o.oddAt axis) = (i axis).val ∧
        ProbeSafe o.count (o.oddAt axis) j ((o.scale.intervals : Rat)*p axis) := by
    let k := (i axis).val/2
    have repr : 2*k+parityBit (o.oddAt axis) = (i axis).val := by
      rw [← axisParity o i parity axis]
      exact Nat.div_add_mod .. |>.trans rfl
    have loc : (i axis).val ≤ o.scale.intervals := Nat.le_of_lt_succ (i axis).isLt
    have intervalEq : o.scale.intervals = 2*o.count-1 := mesaScale_intervals o
    have fits : k < o.count := by
      have p := mesaOracle_count_pos o
      omega
    have mulEq : (o.scale.intervals : Rat)*gridPoint i axis = ((i axis).val : Rat) := by
      unfold gridPoint
      field_simp
    have close : |(o.scale.intervals : Rat)*p axis-(2*(k : Rat)+(parityBit (o.oddAt axis) : Rat))| ≤ 3/4 := by
      have castRepr : 2*(k : Rat)+(parityBit (o.oddAt axis) : Rat) = ((i axis).val : Rat) := by exact_mod_cast repr
      rw [castRepr,← mulEq,← mul_sub,abs_mul,abs_of_pos nPos]
      apply (mul_le_mul_of_nonneg_left (near axis) nPos.le).trans_eq
      unfold meshSize
      field_simp
    obtain ⟨eq,reliable⟩ := nearCenter_probe o.count (o.oddAt axis) j ((o.scale.intervals : Rat)*p axis) k fits close
    exact ⟨by rw [MesaOracle.bucket,eq,repr],reliable⟩
  exact ⟨funext (fun a => Fin.ext (axis a).1),fun a => (axis a).2⟩

end TFNP.QuadraticKKT.StaircaseSmoothing
