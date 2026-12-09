import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.LocalGadgets
import TFNP.Problems.RestrictedPureCircuit

/-!
# Replacing multiple input occurrences with purification chains

Visit the input occurrences in gate order. For each occurrence, a PURIFY
gate consumes the current copy of the original wire and produces a leaf for
this occurrence and a continuation for later occurrences. The continuation
table holds one wire index per original variable.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Appendix A.2, Step 1 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

private def current (frontier : List Nat) (wire : Nat) : Nat := frontier[wire]?.getD 0

private def fanoutGates (frontier : List Nat) (fresh : Nat) : List Nat → List Gate
  | [] => []
  | wire :: rest =>
    .purify (current frontier wire) fresh (fresh + 1) ::
      fanoutGates (frontier.set wire (fresh + 1)) (fresh + 2) rest

private def useLeaves (fresh : Nat) : Gate → Gate
  | .not _ out => .not fresh out
  | .nor _ _ out => .nor fresh (fresh + 2) out
  | .and _ _ out => .and fresh (fresh + 2) out
  | .purify _ l r => .purify fresh l r

private def leafGates (fresh : Nat) : List Gate → List Gate
  | [] => []
  | g :: gs => useLeaves fresh g :: leafGates (fresh + 2 * g.inputs.length) gs

/-- Assign a distinct leaf to each input occurrence without renumbering the original wires. -/
def separateInputs (x : Instance) : Instance :=
  let n := x.nodes.length
  let occurrences := x.gates.flatMap Gate.inputs
  ⟨x.nodes ++ List.replicate (2 * occurrences.length) (),
    leafGates n x.gates ++ fanoutGates (List.range n) n occurrences⟩

private theorem useLeaves_inputs (fresh : Nat) (g : Gate) :
    (useLeaves fresh g).inputs = List.range' fresh g.inputs.length 2 := by cases g <;> rfl

private theorem useLeaves_outputs (fresh : Nat) (g : Gate) :
    (useLeaves fresh g).outputs = g.outputs := by cases g <;> rfl

private theorem leaves_inputs (fresh : Nat) (gs : List Gate) :
    (leafGates fresh gs).flatMap Gate.inputs = List.range' fresh (gs.flatMap Gate.inputs).length 2 := by
  induction gs generalizing fresh with
  | nil => rfl
  | cons g gs ih =>
    simp only [leafGates, List.flatMap_cons, useLeaves_inputs, ih, List.length_append]
    rw [List.range'_append]

private theorem leaves_outputs (fresh : Nat) (gs : List Gate) :
    (leafGates fresh gs).flatMap Gate.outputs = gs.flatMap Gate.outputs := by
  induction gs generalizing fresh with
  | nil => rfl
  | cons g gs ih => simp only [leafGates, List.flatMap_cons, useLeaves_outputs, ih]

private theorem fanout_outputs (frontier : List Nat) (fresh : Nat) (requests : List Nat) :
    (fanoutGates frontier fresh requests).flatMap Gate.outputs = List.range' fresh (2 * requests.length) := by
  induction requests generalizing frontier fresh with
  | nil => rfl
  | cons wire rest ih =>
    have count : 2 * (wire :: rest).length = 2 * rest.length + 1 + 1 := by simp; omega
    simp only [fanoutGates, List.flatMap_cons, Gate.outputs, ih, count, List.range'_succ, List.cons_append,
      List.nil_append]

private theorem replace_perm (frontier : List Nat) (wire carry : Nat) (hw : wire < frontier.length) :
    (current frontier wire :: frontier.set wire carry).Perm (carry :: frontier) := by
  induction frontier generalizing wire with
  | nil => simp at hw
  | cons head rest ih =>
    cases wire with
    | zero => exact List.Perm.swap _ _ _
    | succ wire =>
      have remaining : wire < rest.length := by simpa using hw
      have perm := ih wire remaining
      change (current rest wire :: head :: rest.set wire carry).Perm (carry :: head :: rest)
      exact (List.Perm.swap _ _ _).trans ((perm.cons head).trans (List.Perm.swap _ _ _))

private theorem frontier_bound (frontier : List Nat) {fresh wire : Nat}
    (hw : wire < frontier.length) (bounded : ∀ v ∈ frontier, v < fresh) :
    ∀ v ∈ frontier.set wire (fresh + 1), v < fresh + 2 := by
  intro v hv
  have inside := (replace_perm frontier wire (fresh + 1) hw).mem_iff.mp (List.mem_cons_of_mem _ hv)
  rcases List.mem_cons.mp inside with rfl | old
  · omega
  · exact (bounded v old).trans (by omega)

private theorem frontier_current (frontier : List Nat) {wire : Nat} (hw : wire < frontier.length) :
    current frontier wire ∈ frontier := by
  unfold current
  rw [List.getElem?_eq_getElem hw]
  exact List.getElem_mem hw

private theorem wires_of_fanout_input (frontier : List Nat) (fresh : Nat) (requests : List Nat)
    (requestsBound : ∀ w ∈ requests, w < frontier.length) :
    ∀ v ∈ (fanoutGates frontier fresh requests).flatMap Gate.inputs,
      v ∈ frontier ∨ ∃ j < requests.length, v = fresh + 2 * j + 1 := by
  induction requests generalizing frontier fresh with
  | nil => simp [fanoutGates]
  | cons wire rest ih =>
    have hwire := requestsBound wire (List.mem_cons_self ..)
    intro v hv
    simp only [fanoutGates, List.flatMap_cons, Gate.inputs, List.cons_append, List.nil_append,
      List.mem_cons] at hv
    rcases hv with rfl | more
    · exact Or.inl (frontier_current frontier hwire)
    · have bound : ∀ w ∈ rest, w < (frontier.set wire (fresh + 1)).length := by
        intro w hw
        rw [List.length_set]
        exact requestsBound w (List.mem_cons_of_mem _ hw)
      rcases ih _ _ bound v more with updated | ⟨j, hj, address⟩
      · have inside := (replace_perm frontier wire (fresh + 1) hwire).mem_iff.mp
          (List.mem_cons_of_mem _ updated)
        rcases List.mem_cons.mp inside with rfl | old
        · exact Or.inr ⟨0, by simp, by omega⟩
        · exact Or.inl old
      · exact Or.inr ⟨j + 1, by simp; omega, by omega⟩

private theorem fanout_unique (frontier : List Nat) (fresh : Nat) (requests : List Nat)
    (requestsBound : ∀ w ∈ requests, w < frontier.length)
    (unique : frontier.Nodup) (bounded : ∀ v ∈ frontier, v < fresh) :
    ((fanoutGates frontier fresh requests).flatMap Gate.inputs).Nodup := by
  induction requests generalizing frontier fresh with
  | nil => simp [fanoutGates]
  | cons wire rest ih =>
    have hwire := requestsBound wire (List.mem_cons_self ..)
    let moved := frontier.set wire (fresh + 1)
    have carryFree : fresh + 1 ∉ frontier := fun h => by have := bounded _ h; omega
    have newUnique : (current frontier wire :: moved).Nodup :=
      (replace_perm frontier wire (fresh + 1) hwire).nodup_iff.mpr (List.nodup_cons.mpr ⟨carryFree, unique⟩)
    have restBound : ∀ w ∈ rest, w < moved.length := by
      intro w hw
      simpa only [moved, List.length_set] using requestsBound w (List.mem_cons_of_mem _ hw)
    change (current frontier wire :: (fanoutGates moved (fresh + 2) rest).flatMap Gate.inputs).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, ih moved (fresh + 2) restBound (List.nodup_cons.mp newUnique).2
      (frontier_bound frontier hwire bounded)⟩
    intro reused
    rcases wires_of_fanout_input moved (fresh + 2) rest restBound _ reused with same | later
    · exact (List.nodup_cons.mp newUnique).1 same
    · obtain ⟨j, _, address⟩ := later
      have low := bounded _ (frontier_current frontier hwire)
      omega

private theorem original_wellFormed (x : Instance) (valid : x.valid = true) :
    ∀ g ∈ x.gates, g.wellFormed x.nodes.length = true := by
  simp only [Instance.valid, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at valid
  exact valid.1.1

private theorem original_wire {n i : Nat} {g : Gate} (valid : g.wellFormed n = true)
    (hi : i ∈ g.inputs ++ g.outputs) : i < n := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid
  exact valid.1 i hi

private theorem requested_wire (x : Instance) (valid : x.valid = true)
    (w : Nat) (hw : w ∈ x.gates.flatMap Gate.inputs) : w < x.nodes.length := by
  obtain ⟨g, hg, input⟩ := List.mem_flatMap.mp hw
  exact original_wire (original_wellFormed x valid g hg) (List.mem_append_left _ input)

private theorem useLeaves_wellFormed (g : Gate) {n fresh cap : Nat}
    (good : g.wellFormed n = true) (old : n ≤ fresh) (new : fresh + 2 * g.inputs.length ≤ cap) :
    (useLeaves fresh g).wellFormed cap = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, useLeaves_inputs, useLeaves_outputs]
  have oldOut (v : Nat) (hv : v ∈ g.outputs) : v < n := original_wire good (List.mem_append_right _ hv)
  have high (v : Nat) (hv : v ∈ List.range' fresh g.inputs.length 2) : fresh ≤ v ∧ v < cap := by
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hv
    omega
  constructor
  · intro v hv
    rcases List.mem_append.mp hv with leaf | output
    · exact (high v leaf).2
    · have low := oldOut v output
      omega
  · have original := good
    simp only [Gate.wellFormed, Bool.and_eq_true, beq_iff_eq] at original
    have outputUnique := (List.nodup_append'.mp (List.nodup_iff_length_dedup_eq.mpr original.2)).2.1
    refine List.nodup_iff_length_dedup_eq.mp (List.nodup_append'.mpr
      ⟨List.nodup_range' 2, outputUnique, List.disjoint_left.mpr ?_⟩)
    intro v leaf out
    have left := (high v leaf).1
    have right := oldOut v out
    omega

private theorem leafGates_wellFormed (gs : List Gate) {n fresh cap : Nat}
    (good : ∀ g ∈ gs, g.wellFormed n = true) (old : n ≤ fresh)
    (new : fresh + 2 * (gs.flatMap Gate.inputs).length ≤ cap) :
    ∀ g ∈ leafGates fresh gs, g.wellFormed cap = true := by
  induction gs generalizing fresh with
  | nil => simp [leafGates]
  | cons g gs ih =>
    simp only [List.flatMap_cons, List.length_append] at new
    intro h hm
    change h ∈ useLeaves fresh g :: leafGates (fresh + 2 * g.inputs.length) gs at hm
    rcases List.mem_cons.mp hm with rfl | later
    · exact useLeaves_wellFormed g (good g (List.mem_cons_self ..)) old (by omega)
    · exact ih (fun gate hp => good gate (List.mem_cons_of_mem _ hp)) (by omega) (by omega) h later

private theorem fanoutGates_wellFormed (frontier : List Nat) (requests : List Nat) {fresh cap : Nat}
    (requestsBound : ∀ w ∈ requests, w < frontier.length) (bounded : ∀ v ∈ frontier, v < fresh)
    (capBound : fresh + 2 * requests.length ≤ cap) :
    ∀ g ∈ fanoutGates frontier fresh requests, g.wellFormed cap = true := by
  induction requests generalizing frontier fresh with
  | nil => simp [fanoutGates]
  | cons wire rest ih =>
    have hwire := requestsBound wire (List.mem_cons_self ..)
    simp only [List.length_cons] at capBound
    intro g hg
    change g ∈ .purify (current frontier wire) fresh (fresh + 1) ::
      fanoutGates (frontier.set wire (fresh + 1)) (fresh + 2) rest at hg
    rcases List.mem_cons.mp hg with rfl | later
    · have low := bounded _ (frontier_current frontier hwire)
      simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show current frontier wire < cap by omega),
        (show fresh < cap by omega), (show fresh + 1 < cap by omega),
        (show current frontier wire ≠ fresh by omega), (show current frontier wire ≠ fresh + 1 by omega)]
    · have restBound : ∀ w ∈ rest, w < (frontier.set wire (fresh + 1)).length := by
        intro w hw
        rw [List.length_set]
        exact requestsBound w (List.mem_cons_of_mem _ hw)
      exact ih _ restBound (frontier_bound frontier hwire bounded) (by omega) g later

private theorem initial_bounds (n : Nat) : ∀ v ∈ List.range n, v < n :=
  fun _ h => List.mem_range.mp h

theorem separateInputs_valid (x : Instance) (valid : x.valid = true) :
    (separateInputs x).valid = true := by
  let n := x.nodes.length
  let requests := x.gates.flatMap Gate.inputs
  have width : (separateInputs x).nodes.length = n + 2 * requests.length := by
    simp only [separateInputs, List.length_append, List.length_replicate, n, requests]
  have old := valid
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at old
  have outputs : (separateInputs x).outputWires = x.outputWires ++ List.range' n (2 * requests.length) := by
    change (leafGates n x.gates ++ fanoutGates (List.range n) n requests).flatMap Gate.outputs = _
    rw [List.flatMap_append, leaves_outputs, fanout_outputs]
    rfl
  have length : (separateInputs x).outputWires.length = n + 2 * requests.length := by
    simp only [outputs, List.length_append, List.length_range', old.1.2, n]
  have unique : (separateInputs x).outputWires.Nodup := by
    rw [outputs]
    refine List.nodup_append'.mpr ⟨List.nodup_iff_length_dedup_eq.mpr (old.2.trans old.1.2.symm),
      List.nodup_range', List.disjoint_left.mpr ?_⟩
    intro v hv hn
    obtain ⟨g, hg, ho⟩ := List.mem_flatMap.mp hv
    have low := original_wire (original_wellFormed x valid g hg) (List.mem_append_right _ ho)
    have high := (List.mem_range'_1.mp hn).1
    omega
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, width]
  refine ⟨⟨?_, length⟩, (List.nodup_iff_length_dedup_eq.mp unique).trans length⟩
  intro g hg
  rcases List.mem_append.mp hg with source | target
  · exact leafGates_wellFormed x.gates (original_wellFormed x valid) (Nat.le_refl n)
      (Nat.le_refl (n + 2 * requests.length)) g source
  · exact fanoutGates_wellFormed (List.range n) requests
      (fun v hv => by simpa only [List.length_range] using requested_wire x valid v hv)
      (initial_bounds n) (Nat.le_refl (n + 2 * requests.length)) g target

theorem separateInputs_unique (x : Instance) (valid : x.valid = true) :
    ((separateInputs x).gates.flatMap Gate.inputs).Nodup := by
  let n := x.nodes.length
  let requests := x.gates.flatMap Gate.inputs
  have bounds : ∀ w ∈ requests, w < (List.range n).length := by
    intro w hw
    simpa only [List.length_range] using requested_wire x valid w hw
  change ((leafGates n x.gates ++ fanoutGates (List.range n) n requests).flatMap Gate.inputs).Nodup
  rw [List.flatMap_append, leaves_inputs]
  refine List.nodup_append'.mpr ⟨List.nodup_range' 2,
    fanout_unique (List.range n) n requests bounds List.nodup_range (initial_bounds n),
    List.disjoint_left.mpr ?_⟩
  intro v leaf parent
  obtain ⟨j, _, leafAddress⟩ := List.mem_range'.mp leaf
  rcases wires_of_fanout_input (List.range n) n requests bounds v parent with source | ⟨k, _, other⟩
  · have low := List.mem_range.mp source
    omega
  · omega

theorem separateInputs_permitted (x : Instance)
    (allowed : ∀ g ∈ x.gates, RestrictedPureCircuit.permitted g = true) :
    ∀ g ∈ (separateInputs x).gates, RestrictedPureCircuit.permitted g = true := by
  have leaf (gs : List Gate) (h : ∀ g ∈ gs, RestrictedPureCircuit.permitted g = true) (fresh : Nat) :
      ∀ g ∈ leafGates fresh gs, RestrictedPureCircuit.permitted g = true := by
    induction gs generalizing fresh with
    | nil => simp [leafGates]
    | cons g gs ih =>
      intro k hk
      change k ∈ useLeaves fresh g :: leafGates (fresh + 2 * g.inputs.length) gs at hk
      rcases List.mem_cons.mp hk with rfl | keep
      · have source := h g (List.mem_cons_self ..)
        cases g <;> exact source
      · exact ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _ k keep
  have purge (requests : List Nat) (frontier : List Nat) (fresh : Nat) :
      ∀ g ∈ fanoutGates frontier fresh requests, RestrictedPureCircuit.permitted g = true := by
    induction requests generalizing frontier fresh with
    | nil => simp [fanoutGates]
    | cons wire requests ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | other
      · rfl
      · exact ih _ _ _ other
  intro g hg
  rcases List.mem_append.mp hg with orig | copy
  · exact leaf x.gates allowed _ g orig
  · exact purge _ _ _ g copy

private theorem routed_leaves (values : List Value) (frontier : List Nat) (fresh : Nat) (requests : List Nat)
    (bounds : ∀ w ∈ requests, w < frontier.length)
    (copies : ∀ w < frontier.length, Refines (Gate.read values w) (Gate.read values (current frontier w)))
    (accepted : ∀ g ∈ fanoutGates frontier fresh requests, g.accepts values = true) :
    ∀ j (hj : j < requests.length),
      Refines (Gate.read values requests[j]) (Gate.read values (fresh + 2 * j)) := by
  induction requests generalizing frontier fresh with
  | nil => simp
  | cons wire rest ih =>
    have hw := bounds wire (List.mem_cons_self ..)
    have check := accepted (.purify (current frontier wire) fresh (fresh + 1)) (List.mem_cons_self ..)
    have branch := purify_refines _ _ _ check
    intro j hj
    cases j with
    | zero => simpa only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] using
        (copies wire hw).trans branch.1
    | succ j =>
      let moved := frontier.set wire (fresh + 1)
      have remaining : ∀ w ∈ rest, w < moved.length := by
        intro w hm
        simpa only [moved, List.length_set] using bounds w (List.mem_cons_of_mem _ hm)
      have preserves (w : Nat) (h : w < moved.length) :
          Refines (Gate.read values w) (Gate.read values (current moved w)) := by
        have range : w < frontier.length := by simpa only [moved, List.length_set] using h
        by_cases same : w = wire
        · subst w
          change Refines (Gate.read values wire)
            (Gate.read values ((frontier.set wire (fresh + 1))[wire]?.getD 0))
          rw [List.getElem?_set_self hw]
          exact (copies wire hw).trans branch.2
        · change Refines (Gate.read values w)
            (Gate.read values ((frontier.set wire (fresh + 1))[w]?.getD 0))
          rw [List.getElem?_set_ne (Ne.symm same)]
          exact copies w range
      have tailAccept (g : Gate) (hd : g ∈ fanoutGates moved (fresh + 2) rest) : g.accepts values = true :=
        accepted g (List.mem_cons_of_mem _ hd)
      have step := ih moved (fresh + 2) remaining preserves tailAccept j (by simpa using hj)
      simpa only [List.getElem_cons_succ, show fresh + 2 * (j + 1) = fresh + 2 + 2 * j by omega] using step

private theorem useLeaves_recovers (values : List Value) (fresh : Nat) (g : Gate)
    (refined : ∀ j (hj : j < g.inputs.length),
      Refines (Gate.read values g.inputs[j]) (Gate.read values (fresh + 2 * j)))
    (accepted : (useLeaves fresh g).accepts values = true) : g.accepts values = true := by
  cases g with
  | not a out =>
    have first := refined 0 (by simp [Gate.inputs])
    exact acceptsNot_of_refines _ _ _ first accepted
  | nor a b out =>
    have first := refined 0 (by simp [Gate.inputs])
    have second := refined 1 (by simp [Gate.inputs])
    exact acceptsNor_of_refines _ _ _ _ _ first second accepted
  | and a b out =>
    have first := refined 0 (by simp [Gate.inputs])
    have second := refined 1 (by simp [Gate.inputs])
    exact acceptsAnd_of_refines _ _ _ _ _ first second accepted
  | purify a l r =>
    have first := refined 0 (by simp [Gate.inputs])
    exact acceptsPurify_of_refines _ _ _ _ first accepted

private theorem leaves_recovers (values : List Value) (fresh : Nat) (gs : List Gate)
    (refined : ∀ j (hj : j < (gs.flatMap Gate.inputs).length),
      Refines (Gate.read values (gs.flatMap Gate.inputs)[j]) (Gate.read values (fresh + 2 * j)))
    (accepted : ∀ g ∈ leafGates fresh gs, g.accepts values = true) :
    ∀ g ∈ gs, g.accepts values = true := by
  induction gs generalizing fresh with
  | nil => simp
  | cons g gs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with equal | old
    · subst k
      apply useLeaves_recovers values fresh g _ (accepted _ (List.mem_cons_self ..))
      intro j hj
      have large : j < ((g :: gs).flatMap Gate.inputs).length := by
        simp only [List.flatMap_cons, List.length_append]
        omega
      have relation := refined j large
      simpa only [List.flatMap_cons, List.getElem_append_left hj] using relation
    · apply ih (fresh + 2 * g.inputs.length) _ (fun h hh => accepted h (List.mem_cons_of_mem _ hh)) k old
      intro j hj
      have large : g.inputs.length + j < ((g :: gs).flatMap Gate.inputs).length := by
        simp only [List.flatMap_cons, List.length_append]
        omega
      have relation := refined (g.inputs.length + j) large
      have right : g.inputs.length ≤ g.inputs.length + j := by omega
      simpa only [List.flatMap_cons, List.getElem_append_right right, Nat.add_sub_cancel_left,
        Nat.mul_add, Nat.add_assoc] using relation

/-- Take the original wires from an assignment to the fanout expansion. -/
def fanoutAssignment (p : Instance × List Value) : List Value := p.2.take p.1.nodes.length

theorem separateInputs_recovers (x : Instance) (valid : x.valid = true)
    (values : List Value) (width : values.length = (separateInputs x).nodes.length)
    (accepted : ∀ g ∈ (separateInputs x).gates, g.accepts values = true) :
    (fanoutAssignment (x, values)).length = x.nodes.length ∧
      ∀ g ∈ x.gates, g.accepts (fanoutAssignment (x, values)) = true := by
  let n := x.nodes.length
  let requests := x.gates.flatMap Gate.inputs
  have bounds : ∀ w ∈ requests, w < (List.range n).length := by
    intro w hw
    simpa only [List.length_range] using requested_wire x valid w hw
  have original (i : Nat) (hi : i < (List.range n).length) :
      Refines (Gate.read values i) (Gate.read values (current (List.range n) i)) := by
    simp only [current, List.getElem?_eq_getElem hi, List.getElem_range, Option.getD_some]
    exact Or.inr rfl
  have certified := routed_leaves values (List.range n) n requests bounds original
    (fun g hg => accepted g (List.mem_append_right _ hg))
  have solved := leaves_recovers values n x.gates certified
    (fun g hg => accepted g (List.mem_append_left _ hg))
  have enough : x.nodes.length ≤ values.length := by
    rw [width]
    simp [separateInputs]
  refine ⟨by simp [fanoutAssignment, min_eq_left enough], ?_⟩
  intro g hg
  have actual := solved g hg
  have good := original_wellFormed x valid g hg
  have read (i : Nat) (hi : i ∈ g.inputs ++ g.outputs) :
      Gate.read (fanoutAssignment (x, values)) i = Gate.read values i := by
    simp only [Gate.read, fanoutAssignment, List.getElem?_take_of_lt (original_wire good hi)]
  cases g with
  | nor a b out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using actual
  | and a b out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read b (by simp [Gate.inputs, Gate.outputs]), read out (by simp [Gate.inputs, Gate.outputs])] using actual
  | not a out =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read out (by simp [Gate.inputs, Gate.outputs])] using actual
  | purify a l r =>
    simpa only [Gate.accepts, read a (by simp [Gate.inputs, Gate.outputs]),
      read l (by simp [Gate.inputs, Gate.outputs]), read r (by simp [Gate.inputs, Gate.outputs])] using actual

ptime_compile separateInputs

end TFNP.PureCircuit
