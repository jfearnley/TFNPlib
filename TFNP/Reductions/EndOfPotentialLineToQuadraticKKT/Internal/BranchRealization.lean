import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CircuitPerturbations

/-!
# Realizing each branch slope by an actual perturbation

Each branch uses a different perturbation vector. The geometric
radii ensure that the errors in earlier wires stay inside the strict
clipping region selected for the current gate.
-/

namespace TFNP.QuadraticKKT.Backpropagation

def enterValue (g : AffineGate) (offset : Rat) (i : Nat) (y : Nat → Rat) : Nat → Rat :=
  Function.update y i (clip (g.value y offset))

def runClipped : List (AffineGate × Rat) → Nat → (Nat → Rat) → Nat → Rat
  | [], _, y => y
  | (g,offset) :: gs, i, y => runClipped gs (i+1) (enterValue g offset i y)

def trajectory (y dy : Nat → Rat) (t : Rat) : Nat → Rat :=
  fun j => y j + t*dy j

private theorem ClipRegion.near (region : ClipRegion) (a : Rat) (h : region.Holds a) :
    ∃ e > 0, ∀ b, |b-a| ≤ e → region.Holds b := by
  cases region with
  | below =>
    change a < 0 at h
    refine ⟨-a/2, by linarith, fun b hb => ?_⟩
    change b < 0
    linarith only [(abs_le.mp hb).2, h]
  | interior =>
    change 0 < a ∧ a < 1 at h
    refine ⟨min a (1-a)/2, div_pos (lt_min h.1 (sub_pos.mpr h.2)) (by norm_num), ?_⟩
    intro b hb
    change 0 < b ∧ b < 1
    have lo := min_le_left a (1-a)
    have hi := min_le_right a (1-a)
    exact ⟨by linarith only [(abs_le.mp hb).1,lo,h.1],
      by linarith only [(abs_le.mp hb).2,hi,h.2]⟩
  | above =>
    change 1 < a at h
    refine ⟨(a-1)/2, by linarith, fun b hb => ?_⟩
    change 1 < b
    linarith only [(abs_le.mp hb).1, h]

private theorem enterValue_affine (g : AffineGate) (region : ClipRegion) (offset : Rat)
    (i : Nat) (y dy : Nat → Rat) (h : region.Holds (g.value y offset)) :
    ∃ e > 0, ∀ t, |t| ≤ e →
      enterValue g offset i (trajectory y dy t) =
        trajectory (enterValue g offset i y) (enterSlope g region.slope i dy) t := by
  obtain ⟨r,rPos,near⟩ := region.near _ h
  let b := |g.linear dy|+1
  have bPos : 0 < b := by dsimp only [b]; positivity
  refine ⟨r/b, div_pos rPos bPos, ?_⟩
  intro t small
  have changeInput : g.value (trajectory y dy t) offset - g.value y offset = t*g.linear dy := by
    unfold AffineGate.value AffineGate.linear trajectory
    ring
  have error : |g.value (trajectory y dy t) offset - g.value y offset| ≤ r := by
    rw [changeInput, abs_mul]
    have le : |g.linear dy| ≤ b := by dsimp only [b]; linarith
    exact (mul_le_mul_of_nonneg_left le (abs_nonneg _)).trans ((le_div_iff₀ bPos).mp small)
  have step := g.clip_step region y dy offset t h (near _ error)
  funext j
  by_cases eq : j = i
  · subst j
    simp only [enterValue, enterSlope, trajectory, Function.update_self]
    exact step
  · simp only [enterValue, enterSlope, trajectory, Function.update_of_ne eq]

private def PerturbationChoice.region (c : PerturbationChoice) (first : Bool) : ClipRegion :=
  if first then c.first else c.second

private def PerturbationChoice.offset (c : PerturbationChoice) (first : Bool) : Rat :=
  if first then c.shift else -c.shift

private theorem gateRadius_step (k decay : Rat) (kPos : 0 < k) (decayPos : 0 < decay)
    (scale : 6*k*(decay*(1+k)) ≤ 1) (m : Nat) :
    6*k*gateRadius k decay (m+1) ≤ gateRadius k decay m := by
  have eq : 6*k*gateRadius k decay (m+1) = (6*k*(decay*(1+k)))*gateRadius k decay m := by
    unfold gateRadius
    rw [pow_succ]
    ring
  rw [eq]
  exact (mul_le_mul_of_nonneg_right scale (gateRadius_pos k decay kPos decayPos m).le).trans_eq (one_mul _)

private theorem advanceStableStage (g : AffineGate) (c : PerturbationChoice) (i : Nat)
    (x y : Nat → Rat) (k e : Rat) (kPos : 0 < k) (coeff : g.coefficientSize ≤ k)
    (left : g.left < i) (right : g.right < i) (close : ∀ j < i, |y j-x j| ≤ e/k)
    (size : |c.shift| ≤ 4*e) (holds : c.Stable (g.value x 0) e)
    (output : ∃ offset, |offset| ≤ e ∧ x i = clip (g.value x 0 + offset))
    (first : Bool) :
    (c.region first).Holds (g.value y (c.offset first)) ∧
      |enterValue g (c.offset first) i y i - x i| ≤ 6*e := by
  let d := g.value y 0 - g.value x 0
  have eNonneg : 0 ≤ e := by linarith only [size,abs_nonneg c.shift]
  have dBound : |d| ≤ e := by
    have err := g.input_error y x (e/k) (close _ left) (close _ right)
    have eq : k*(e/k) = e := by field_simp
    exact err.trans ((mul_le_mul_of_nonneg_right coeff (div_nonneg eNonneg kPos.le)).trans_eq eq)
  have expansion (offset : Rat) : g.value y offset = g.value x 0 + offset + d := by
    unfold d AffineGate.value
    ring
  obtain ⟨shift,secant,value⟩ := output
  have stable := holds d dBound
  constructor
  · cases first
    · simpa only [PerturbationChoice.region, PerturbationChoice.offset, Bool.false_eq_true, ↓reduceIte,
        expansion, sub_eq_add_neg] using stable.2
    · simpa [PerturbationChoice.region, PerturbationChoice.offset, expansion] using stable.1
  · have offsetBound : |c.offset first| ≤ 4*e := by
      cases first <;> simpa [PerturbationChoice.offset] using size
    rw [enterValue, Function.update_self, expansion, value]
    exact perturbed_output_error _ shift _ d e secant offsetBound dBound

/-- An actual bounded perturbation realizes every formal branch slope
locally, along the specified input direction. -/
theorem realizeBranchSlope (ss : List PerturbedStage) (i : Nat) (x y dy dz : Nat → Rat)
    (k decay : Rat) (kPos : 0 < k) (decayPos : 0 < decay)
    (geo : decay*(1+k) ≤ 1) (scale : 6*k*(decay*(1+k)) ≤ 1)
    (ready : CircuitReady i (ss.map PerturbedStage.gate)) (stable : StableStages k decay x i ss)
    (near : ∀ j < i, ss ≠ [] → |y j-x j| ≤ gateRadius k decay (ss.length-1)/k)
    (branch : BranchSlope (ss.map PerturbedStage.slopeStage) i dy dz) :
    ∃ gs : List (AffineGate × Rat), gs.map Prod.fst = ss.map PerturbedStage.gate ∧
      (∀ g ∈ gs, |g.2| ≤ 4*decay) ∧
      ∃ e > 0, ∀ t, |t| ≤ e →
        runClipped gs i (trajectory y dy t) = trajectory (runClipped gs i y) dz t := by
  induction ss generalizing i y dy dz with
  | nil =>
    cases branch
    exact ⟨[],rfl,by simp,1,by norm_num,fun _ _ => rfl⟩
  | cons s ss ih =>
    let radius := gateRadius k decay ss.length
    obtain ⟨coeff,size,_,regions,output,stableTail⟩ := stable
    have close : ∀ j < i, |y j-x j| ≤ radius/k := by
      intro j before
      simpa only [List.length_cons,Nat.add_sub_cancel] using near j before (by simp)
    have run (first : Bool)
        (after : BranchSlope (ss.map PerturbedStage.slopeStage) (i+1)
          (enterSlope s.gate (s.choice.region first).slope i dy) dz) :
        ∃ gs : List (AffineGate × Rat), gs.map Prod.fst = (s::ss).map PerturbedStage.gate ∧
          (∀ g ∈ gs, |g.2| ≤ 4*decay) ∧ ∃ e > 0, ∀ t, |t| ≤ e →
            runClipped gs i (trajectory y dy t) = trajectory (runClipped gs i y) dz t := by
      let offset := s.choice.offset first
      let region := s.choice.region first
      obtain ⟨holds,err⟩ := advanceStableStage s.gate s.choice i x y k radius kPos coeff
        ready.1.1 ready.1.2.1 close size regions output first
      have updated : ∀ j < i+1, ss ≠ [] →
          |enterValue s.gate offset i y j-x j| ≤ gateRadius k decay (ss.length-1)/k := by
        intro j before nonempty
        have positive : 0 < ss.length := List.length_pos_iff.mpr nonempty
        have previous : ss.length-1+1 = ss.length := by omega
        by_cases atHead : j = i
        · subst j
          apply err.trans
          apply (le_div_iff₀ kPos).mpr
          have step := gateRadius_step k decay kPos decayPos scale (ss.length-1)
          rw [previous] at step
          simpa only [radius,mul_right_comm (6 : Rat)] using step
        · rw [enterValue, Function.update_of_ne atHead]
          apply (close j (by omega)).trans
          have eq : radius = (decay*(1+k))*gateRadius k decay (ss.length-1) := by
            dsimp only [radius]
            nth_rw 1 [← previous]
            unfold gateRadius
            rw [pow_succ]
            ring
          rw [eq]
          exact div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_right geo (gateRadius_pos k decay kPos decayPos _).le).trans_eq (one_mul _))
            kPos.le
      obtain ⟨gs,agrees,bounded,e,ePos,circuit⟩ :=
        ih (i+1) (enterValue s.gate offset i y) (enterSlope s.gate region.slope i dy) dz
          ready.2 stableTail updated after
      obtain ⟨r,rPos,head⟩ := enterValue_affine s.gate region offset i y dy holds
      refine ⟨(s.gate,offset)::gs, by simp [agrees], ?_, min r e, lt_min rPos ePos, ?_⟩
      · intro g member
        rcases List.mem_cons.mp member with eq | tail
        · subst g
          have bound : |offset| ≤ 4*radius := by cases first <;> simpa [offset,PerturbationChoice.offset] using size
          exact bound.trans (mul_le_mul_of_nonneg_left (gateRadius_le k decay kPos decayPos geo _) (by norm_num))
        · exact bounded g tail
      · intro t localStep
        simp only [runClipped]
        rw [head t (localStep.trans (min_le_left _ _))]
        exact circuit t (localStep.trans (min_le_right _ _))
    cases branch with
    | first after => exact run true after
    | second after => exact run false after

end TFNP.QuadraticKKT.Backpropagation
