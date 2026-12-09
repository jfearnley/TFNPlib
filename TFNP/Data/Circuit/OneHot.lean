import TFNP.Data.Circuit.Router

/-! # One-hot encodings for finite machine heads and states -/

namespace TFNP.BooleanCircuit

def oneHot (width position : Nat) : Bits :=
  (List.range width).map (· == position)

@[simp] theorem oneHot_length (width position : Nat) : (oneHot width position).length = width := by
  simp [oneHot]

theorem readWire_oneHot {width position i : Nat} (inside : i < width) :
    readWire (oneHot width position) i = (i == position) := by
  rw [readWire, List.getElem?_eq_getElem (by simpa only [oneHot_length] using inside),
    Option.getD_some]
  simp [oneHot]

theorem mem_incoming {routes : List Nat} {destination source : Nat} :
    source ∈ incoming routes destination ↔ routes[source]? = some destination := by
  constructor
  · intro selected
    obtain ⟨⟨target,wire⟩,there,picked⟩ := List.mem_filterMap.mp selected
    have selection : (if target == destination then some wire else none) = some source := picked
    split at selection
    · rename_i same
      have wireEq := Option.some.inj selection
      subst wire
      have atSource := List.mem_zipIdx_iff_getElem?.mp there
      rw [atSource, show target = destination from beq_iff_eq.mp same]
    · cases selection
  · intro there
    have inside := List.getElem?_eq_some_iff.mp there
    obtain ⟨inside,rfl⟩ := inside
    apply List.mem_filterMap.mpr
    refine ⟨(routes[source],source), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inside), ?_⟩
    simp

theorem routingCircuit_oneHot (routes : List Nat) (ports : List Unit) (pos dest : Nat)
    (wherePos : routes[pos]? = some dest) :
    (routingCircuit (routes,ports)).eval (oneHot routes.length pos) = oneHot ports.length dest := by
  rw [routingCircuit_eval _ _ _ (oneHot_length ..)]
  unfold routingValue oneHot
  apply List.map_congr_left
  intro target _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨source, arrives, high⟩
    change readWire (oneHot routes.length pos) source = true at high
    rw [readWire_oneHot (incoming_lt _ _ _ arrives), beq_iff_eq] at high
    subst source
    have index := mem_incoming.mp arrives
    exact Option.some.inj (index.symm.trans wherePos)
  · intro same
    subst target
    have arrives := mem_incoming.mpr wherePos
    refine ⟨pos,arrives,?_⟩
    change readWire (oneHot routes.length pos) pos = true
    rw [readWire_oneHot (incoming_lt _ _ _ arrives), beq_self_eq_true]

def oneHotFor (input : List Unit × Nat) : Bits :=
  (List.range input.1.length).map (· == input.2)

ptime_compile oneHotFor

end TFNP.BooleanCircuit
