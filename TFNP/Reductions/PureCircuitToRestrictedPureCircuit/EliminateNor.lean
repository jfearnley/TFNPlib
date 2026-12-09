import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.LocalGadgets
import TFNP.Problems.RestrictedPureCircuit

/-!
# Eliminating NOR gates

A NOR gate is replaced by two NOT gates and an AND gate. The two new
wires are assigned distinct consecutive indices beyond the original wires.
The old output of the NOR is the output of the new AND.
-/

namespace TFNP.PureCircuit

private def Gate.isNor : Gate → Bool
  | .nor .. => true
  | _ => false

private def expandNor (fresh : Nat) (gate : Gate) : List Gate :=
  match gate with
  | .nor a b out => [.not a fresh, .not b (fresh + 1), .and fresh (fresh + 1) out]
  | _ => [gate]

def eliminateNors (fresh : Nat) : List Gate → List Gate
  | [] => []
  | gate :: rest =>
    expandNor fresh gate ++ eliminateNors (fresh + if gate.isNor then 2 else 0) rest

def eliminateNor (input : Instance) : Instance :=
  ⟨input.nodes ++ List.replicate (2 * input.gates.countP Gate.isNor) (),
    eliminateNors input.nodes.length input.gates⟩

private theorem baseOutputs (gates : List Gate) (h : ∀ g ∈ gates, g.baseGate = true)
    (fresh : Nat) :
    ((eliminateNors fresh gates).flatMap Gate.outputs).Perm
      (List.range' fresh (2 * gates.countP Gate.isNor) ++ gates.flatMap Gate.outputs) := by
  induction gates generalizing fresh with
  | nil => rfl
  | cons g gs ih =>
    have base := h g (List.mem_cons_self ..)
    have tail := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    cases g with
    | not a o => simp [Gate.baseGate] at base
    | and a b o => simp [Gate.baseGate] at base
    | purify a l r =>
      simp only [eliminateNors, expandNor, Gate.isNor, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        List.flatMap_cons, List.countP_cons, Gate.outputs,
        List.cons_append]
      refine (List.Perm.cons l (List.Perm.cons r (tail fresh))).trans ?_
      let added := List.range' fresh (2 * gs.countP Gate.isNor)
      let previous := gs.flatMap Gate.outputs
      change ([l, r] ++ (added ++ previous)).Perm (added ++ ([l, r] ++ previous))
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    | nor a b o =>
      have count : 2 * ((Gate.nor a b o) :: gs).countP Gate.isNor =
          2 * gs.countP Gate.isNor + 2 := by simp [List.countP_cons, Gate.isNor, Nat.mul_add]
      simp only [eliminateNors, expandNor, Gate.isNor, ↓reduceIte, List.cons_append,
        List.nil_append, List.flatMap_cons, Gate.outputs, count, List.range'_succ]
      have shifted : (fresh + 1 + 1) = fresh + 2 := by omega
      rw [shifted]
      exact (List.Perm.cons fresh (List.Perm.cons (fresh + 1)
        ((List.Perm.cons o (tail (fresh + 2))).trans List.perm_middle.symm)))

private theorem expansionPermitted (g : Gate) (base : g.baseGate = true) (fresh : Nat) :
    ∀ z ∈ expandNor fresh g, RestrictedPureCircuit.permitted z = true := by
  cases g <;> simp_all [Gate.baseGate, expandNor, RestrictedPureCircuit.permitted]

theorem eliminateNor_permitted (input : Instance) (valid : input.validBase = true) :
    ∀ z ∈ (eliminateNor input).gates, RestrictedPureCircuit.permitted z = true := by
  have ok := valid
  simp only [Instance.validBase, Bool.and_eq_true, List.all_eq_true] at ok
  change ∀ z ∈ eliminateNors input.nodes.length input.gates, RestrictedPureCircuit.permitted z = true
  generalize input.gates = gs at *
  suffices ∀ k : Nat, ∀ z ∈ eliminateNors k gs, RestrictedPureCircuit.permitted z = true
    from this _
  have base := ok.2
  clear ok valid
  induction gs with
  | nil => simp [eliminateNors]
  | cons g gs ih =>
    intro k z hz
    rcases List.mem_append.mp hz with head | tail
    · exact expansionPermitted g (base _ (List.mem_cons_self ..)) k z head
    · exact ih (fun g h => base g (List.mem_cons_of_mem _ h)) _ _ tail

private theorem wellFormedAt (gate : Gate) {bound : Nat}
    (range : ∀ i ∈ gate.inputs ++ gate.outputs, i < bound)
    (distinct : (gate.inputs ++ gate.outputs).Nodup) : gate.wellFormed bound = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨range, List.nodup_iff_length_dedup_eq.mp distinct⟩

private theorem wellFormed_mono {source limit : Nat} (gate : Gate)
    (good : gate.wellFormed source = true) (sizes : source ≤ limit) :
    gate.wellFormed limit = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at good ⊢
  exact ⟨fun i hi => (good.1 i hi).trans_le sizes, good.2⟩

private theorem expansion_wellFormed (gate : Gate) {source fresh limit : Nat}
    (good : gate.wellFormed source = true) (sourceBound : source ≤ fresh)
    (newBound : fresh + (if gate.isNor then 2 else 0) ≤ limit) :
    ∀ g ∈ expandNor fresh gate, g.wellFormed limit = true := by
  have bound : source ≤ limit := sourceBound.trans (Nat.le_trans (Nat.le_add_right _ _) newBound)
  cases gate with
  | not a out =>
    intro g h
    have eq : g = .not a out := by simpa [expandNor] using h
    exact eq.symm ▸ wellFormed_mono _ good bound
  | and a b out =>
    intro g h
    have eq : g = .and a b out := by simpa [expandNor] using h
    exact eq.symm ▸ wellFormed_mono _ good bound
  | purify a l r =>
    intro g h
    have eq : g = .purify a l r := by simpa [expandNor] using h
    exact eq.symm ▸ wellFormed_mono _ good bound
  | nor a b out =>
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Gate.inputs, Gate.outputs, List.cons_append, List.nil_append] at good
    have ha := good.1 a (by simp)
    have hb := good.1 b (by simp)
    have ho := good.1 out (by simp)
    have fa : a < fresh := ha.trans_le sourceBound
    have fb : b < fresh := hb.trans_le sourceBound
    have fo : out < fresh := ho.trans_le sourceBound
    change fresh + 2 ≤ limit at newBound
    have hFresh : fresh < limit := by omega
    have hNext : fresh + 1 < limit := by omega
    intro g h
    have eq : g = .not a fresh ∨ g = .not b (fresh + 1) ∨ g = .and fresh (fresh + 1) out := by
      simpa [expandNor] using h
    rcases eq with rfl | rfl | rfl
    · apply wellFormedAt
      · simp [Gate.inputs, Gate.outputs, ha.trans_le bound, hFresh]
      · simp [Gate.inputs, Gate.outputs, fa.ne]
    · apply wellFormedAt
      · simp [Gate.inputs, Gate.outputs, hb.trans_le bound, hNext]
      · simp [Gate.inputs, Gate.outputs, (show b < fresh + 1 by omega).ne]
    · apply wellFormedAt
      · simp [Gate.inputs, Gate.outputs, hFresh, hNext, ho.trans_le bound]
      · simp [Gate.inputs, Gate.outputs, fo.ne', (show out < fresh + 1 by omega).ne']

private theorem all_expansions_wellFormed (gates : List Gate) {source fresh limit : Nat}
    (good : ∀ gate ∈ gates, gate.wellFormed source = true) (sourceBound : source ≤ fresh)
    (last : fresh + 2 * gates.countP Gate.isNor ≤ limit) :
    ∀ g ∈ eliminateNors fresh gates, g.wellFormed limit = true := by
  induction gates generalizing fresh with
  | nil => simp [eliminateNors]
  | cons gate gates ih =>
    let next := fresh + if gate.isNor then 2 else 0
    have nextBound : next + 2 * gates.countP Gate.isNor ≤ limit := by
      cases value : gate.isNor <;>
        (simp only [next, value, List.countP_cons, Bool.false_eq_true, ↓reduceIte] at last ⊢
         omega)
    intro g h
    rcases List.mem_append.mp h with first | rest
    · exact expansion_wellFormed gate (good _ (List.mem_cons_self ..)) sourceBound
        ((Nat.le_add_right _ _).trans nextBound) g first
    · exact ih (fun d hd => good _ (List.mem_cons_of_mem _ hd))
        (sourceBound.trans (Nat.le_add_right _ _)) nextBound _ rest

theorem eliminateNor_valid (input : Instance) (valid : input.validBase = true) :
    (eliminateNor input).valid = true := by
  have h := valid
  simp only [Instance.validBase, Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨wellFormed, oldLength⟩, oldNodup⟩, oldBase⟩ := h
  let fresh := input.nodes.length
  let extra := 2 * input.gates.countP Gate.isNor
  have newWidth : (eliminateNor input).nodes.length = fresh + extra := by
    simp [eliminateNor, fresh, extra]
  have outputPerm := baseOutputs input.gates oldBase fresh
  have width : (eliminateNor input).outputWires.length = (eliminateNor input).nodes.length := by
    rw [newWidth]
    have same := outputPerm.length_eq
    simp only [List.length_append, List.length_range'] at same
    change ((eliminateNors fresh input.gates).flatMap Gate.outputs).length = _
    have count : (input.gates.flatMap Gate.outputs).length = fresh := oldLength
    omega
  have allOld (i : Nat) (hi : i ∈ input.outputWires) : i < fresh := by
    obtain ⟨g, member, out⟩ := List.mem_flatMap.mp hi
    have good := wellFormed g member
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at good
    exact good.1 i (List.mem_append_right _ out)
  have combined : (List.range' fresh extra ++ input.outputWires).Nodup := by
    apply List.nodup_append'.mpr
    refine ⟨List.nodup_range', List.nodup_iff_length_dedup_eq.mpr (oldNodup.trans oldLength.symm), ?_⟩
    apply List.disjoint_left.mpr
    intro i added used
    have lower := (List.mem_range'_1.mp added).1
    exact not_lt_of_ge lower (allOld i used)
  have uniq : (eliminateNor input).outputWires.Nodup := outputPerm.nodup_iff.mpr combined
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨?_, width⟩, (List.nodup_iff_length_dedup_eq.mp uniq).trans width⟩
  rw [newWidth]
  exact all_expansions_wellFormed input.gates wellFormed (Nat.le_refl _) (Nat.le_refl _)

private theorem gate_kept (gates : List Gate) (k : Nat) (gate : Gate) (h : gate ∈ gates) :
    ∃ fresh, ∀ z ∈ expandNor fresh gate, z ∈ eliminateNors k gates := by
  induction gates generalizing k with
  | nil => simp at h
  | cons g gs ih =>
    rcases List.mem_cons.mp h with rfl | occurs
    · exact ⟨k, fun z hz => List.mem_append_left _ hz⟩
    · obtain ⟨fresh, included⟩ := ih (k + if g.isNor then 2 else 0) occurs
      exact ⟨fresh, fun z hz => List.mem_append_right _ (included z hz)⟩

theorem original_accepts (gates : List Gate) (k : Nat) (assignment : List Value)
    (accepted : ∀ g ∈ eliminateNors k gates, g.accepts assignment = true) :
    ∀ g ∈ gates, g.accepts assignment = true := by
  intro gate inSource
  obtain ⟨fresh, includes⟩ := gate_kept gates k gate inSource
  have check (g : Gate) (h : g ∈ expandNor fresh gate) : g.accepts assignment = true :=
    accepted g (includes g h)
  cases gate with
  | nor a b out =>
    have first := check (.not a fresh) (by simp [expandNor])
    have second := check (.not b (fresh+1)) (by simp [expandNor])
    have final := check (.and fresh (fresh+1) out) (by simp [expandNor])
    exact nor_via_not_and _ _ _ _ _ first second final
  | not a out => exact check _ (by simp [expandNor])
  | and a b out => exact check _ (by simp [expandNor])
  | purify a l r => exact check _ (by simp [expandNor])

def restrictNorAssignment (input : Instance × List Value) : List Value :=
  input.2.take input.1.nodes.length

theorem eliminateNor_recovers (input : Instance) (valid : input.validBase = true)
    (values : List Value) (width : values.length = (eliminateNor input).nodes.length)
    (accepted : ∀ g ∈ (eliminateNor input).gates, g.accepts values = true) :
    IsSolution input (.assignment (restrictNorAssignment (input, values))) := by
  have sameWidth : (restrictNorAssignment (input, values)).length = input.nodes.length := by
    have enough : input.nodes.length ≤ values.length := by
      rw [width]
      simp [eliminateNor]
    simp [restrictNorAssignment, min_eq_left enough]
  have facts := valid
  simp only [Instance.validBase, Instance.valid, Bool.and_eq_true, List.all_eq_true] at facts
  have inherited := original_accepts input.gates input.nodes.length values accepted
  have preserves (g : Gate) (member : g ∈ input.gates) : g.accepts (restrictNorAssignment (input, values)) = true := by
    have h := inherited g member
    have safe := facts.1.1.1 g member
    simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at safe
    have read (i : Nat) (hi : i ∈ g.inputs ++ g.outputs) :
        Gate.read (restrictNorAssignment (input, values)) i = Gate.read values i := by
      simp only [Gate.read, restrictNorAssignment, List.getElem?_take_of_lt (safe.1 i hi)]
    cases g with
    | nor a b out =>
      simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
        read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using h
    | and a b out =>
      simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
        read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using h
    | not a out =>
      simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
        read out (by simp [Gate.inputs, Gate.outputs])] using h
    | purify a l r =>
      simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
        read l (by simp [Gate.inputs, Gate.outputs]), read r (by simp [Gate.inputs, Gate.outputs])] using h
  simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  exact ⟨⟨valid, sameWidth⟩, preserves⟩

ptime_compile eliminateNor
ptime_compile restrictNorAssignment

end TFNP.PureCircuit
