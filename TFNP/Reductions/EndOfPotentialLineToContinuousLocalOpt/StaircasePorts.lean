import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCharts

/-! # Coarse vertices are balanced away from recoverable endpoints -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine PlanarPath

/-- The incoming west arm is present at the distinguished source because
the continuous embedding extends that horizontal track past the boundary. -/
def extendedWest (x : EndOfPotentialLine.Instance) (p : GridPoint) : Bool :=
  (p.x == 0 && p.y == 0) || staircaseWest x p

theorem staircaseOutgoing_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    (staircaseEast x p || staircaseNorth x p) = true ↔
      ∃ q, staircaseEdge (meteredWireGraph x valid) (wireAddress x) p q := by
  rw [Bool.or_eq_true,staircaseEast_correct x valid,staircaseNorth_correct x valid,staircase_outgoing_arms]

theorem staircaseIncoming_correct (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (p : GridPoint) :
    (staircaseWest x p || staircaseSouth x p) = true ↔
      ∃ q, staircaseEdge (meteredWireGraph x valid) (wireAddress x) q p := by
  rw [Bool.or_eq_true,staircaseWest_correct x valid,staircaseSouth_correct x valid,staircase_incoming_arms]

theorem staircase_outgoing_diagonal (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : Nat)
    (outgoing : (staircaseEast x (diagonal a) || staircaseNorth x (diagonal a)) = true) :
    ∃ v, readWireAddress x a = some v := by
  obtain ⟨q,b,c,edge,step | step⟩ := (staircaseOutgoing_correct x valid _).mp outgoing
  · have same : a = wireAddress x b := step.1
    exact ⟨b,same ▸ readWireAddress_address x b⟩
  · obtain ⟨col,_,_,inc,hi⟩ := step
    change a = wireAddress x c at col
    change a+1 = q.y at inc
    omega

theorem staircase_incoming_diagonal (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a : Nat)
    (incoming : (staircaseWest x (diagonal a) || staircaseSouth x (diagonal a)) = true) :
    ∃ v, readWireAddress x a = some v := by
  obtain ⟨q,b,c,edge,step | step⟩ := (staircaseIncoming_correct x valid _).mp incoming
  · obtain ⟨_,row,lo,inc,_⟩ := step
    change a = wireAddress x b at row
    change q.x+1 = a at inc
    omega
  · have same : a = wireAddress x c := step.2.1
    exact ⟨c,same ▸ readWireAddress_address x c⟩

theorem staircase_ports_balance_or_endpoint (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (p : GridPoint) :
    (staircaseEast x p || staircaseNorth x p) = (extendedWest x p || staircaseSouth x p) ∨
      ∃ a v, p = diagonal a ∧ a ≠ 0 ∧ readWireAddress x a = some v ∧
        EndOfPotentialLine.IsSolution x (readIncreasingEndpoint x (vertexWires v.val)) := by
  rcases p with ⟨a,b⟩
  by_cases same : a = b
  · subst b
    change (staircaseEast x (diagonal a) || staircaseNorth x (diagonal a)) =
      (extendedWest x (diagonal a) || staircaseSouth x (diagonal a)) ∨ _
    by_cases origin : a = 0
    · subst a
      left
      let source := wireGraphStart x
      have next := (wireGraphStart_ready x valid ready).2
      have atSource := (staircase_at_diagonal (meteredWireGraph x valid) (wireAddress x)
        (wireAddress_injective x) (wireAddress_increases x valid) source).1.mpr next
      change ∃ q, staircaseEdge (meteredWireGraph x valid) (wireAddress x)
        (diagonal (wireAddress x (wireGraphStart x))) q at atSource
      rw [wireGraphStart_address x valid] at atSource
      have eastOrNorth := (staircaseOutgoing_correct x valid (diagonal 0)).mpr atSource
      simpa only [diagonal,extendedWest,beq_self_eq_true,Bool.and_self,Bool.true_or] using eastOrNorth
    · have extend : extendedWest x (diagonal a) = staircaseWest x (diagonal a) := by
        simp [extendedWest,diagonal,origin]
      rw [extend]
      by_cases equal : (staircaseEast x (diagonal a) || staircaseNorth x (diagonal a)) =
          (staircaseWest x (diagonal a) || staircaseSouth x (diagonal a))
      · exact Or.inl equal
      · have read : ∃ v, readWireAddress x a = some v := by
          by_cases out : (staircaseEast x (diagonal a) || staircaseNorth x (diagonal a)) = true
          · exact staircase_outgoing_diagonal x valid a out
          · have enter : (staircaseWest x (diagonal a) || staircaseSouth x (diagonal a)) = true := by
              cases h : staircaseWest x (diagonal a) || staircaseSouth x (diagonal a)
              · exact False.elim (equal ((Bool.eq_false_iff.mpr out).trans h.symm))
              · rfl
            exact staircase_incoming_diagonal x valid a enter
        obtain ⟨v,decoded⟩ := read
        have address := wireAddress_read x a v decoded
        have atVertex := staircase_at_diagonal (meteredWireGraph x valid) (wireAddress x)
          (wireAddress_injective x) (wireAddress_increases x valid) v
        rw [address] at atVertex
        have out := (staircaseOutgoing_correct x valid (diagonal a)).trans atVertex.1
        have enter := (staircaseIncoming_correct x valid (diagonal a)).trans atVertex.2
        exact Or.inr ⟨a,v,rfl,origin,decoded,wireGraph_endpoint x valid v (address ▸ origin)
          (fun both => equal (Bool.eq_iff_iff.mpr (out.trans ((by rw [both]) : _ = true ↔ _ = true) |>.trans enter.symm)))⟩
  · left
    have extend : extendedWest x ⟨a,b⟩ = staircaseWest x ⟨a,b⟩ := by
      have notOrigin : ¬(a = 0 ∧ b = 0) := by omega
      simp only [extendedWest,Bool.or_eq_right_iff_imp, Bool.and_eq_true_iff,beq_iff_eq]
      exact fun h => (notOrigin h).elim
    rw [extend]
    apply Bool.eq_iff_iff.mpr
    rw [staircaseOutgoing_correct x valid,staircaseIncoming_correct x valid]
    exact staircase_internal_degree _ _ _ same

end TFNP.MeteredSubdivision
