import TFNP.Data.Circuit.MaskedRead
import TFNP.Data.Circuit.WireProjection

/-! # Reading a positional bank from a larger Boolean circuit -/

namespace TFNP.BooleanCircuit

def bankPairs (axes : List Unit) (head data : Nat) : List (Nat × Nat) :=
  (List.range axes.length).map fun i => (head+i,data+i)

def readBankCircuit (input : List Unit × List Unit × Nat × Nat) : BooleanCircuit :=
  let (ports,axes,head,data) := input
  maskedRead (ports,bankPairs axes head data)

theorem oneHot_at {n : Nat} (position : Fin n) :
    oneHot n position.val = List.ofFn (fun i : Fin n => i.val == position.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [oneHot]

theorem any_oneHot_ofFn {n : Nat} (position : Fin n) (value : Fin n → Bool) :
    (List.ofFn (fun i => (i.val == position.val) && value i)).any id = value position := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,id_eq,List.mem_ofFn]
  constructor
  · rintro ⟨b,⟨i,rfl⟩,yes⟩
    obtain ⟨atHead,valueTrue⟩ := Bool.and_eq_true_iff.mp yes
    rwa [show i = position from Fin.ext (beq_iff_eq.mp atHead)] at valueTrue
  · intro yes
    refine ⟨true,⟨position,?_⟩,rfl⟩
    simp [yes]

theorem readBankCircuit_correct (ports axes : List Unit) (head data : Nat) (v : Bits)
    (width : v.length = ports.length) (headBound : head+axes.length ≤ ports.length)
    (dataBound : data+axes.length ≤ ports.length) (position : Fin axes.length)
    (values : Fin axes.length → Bool)
    (isHead : ∀ i : Fin axes.length, readWire v (head+i.val) = (i.val == position.val))
    (reads : ∀ i : Fin axes.length, readWire v (data+i.val) = values i) :
    (readBankCircuit (ports,axes,head,data)).valid = true ∧
      (readBankCircuit (ports,axes,head,data)).eval v = [values position] := by
  have members (c : Nat × Nat) (hc : c ∈ bankPairs axes head data) :
      c.1 < ports.length ∧ c.2 < ports.length := by
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp hc
    have hi := List.mem_range.mp within
    exact ⟨(Nat.add_lt_add_left hi _).trans_le headBound,(Nat.add_lt_add_left hi _).trans_le dataBound⟩
  have masked := maskedRead_correct ports (bankPairs axes head data) v width members
  refine ⟨masked.1,?_⟩
  change (maskedRead (ports,bankPairs axes head data)).eval v = _
  rw [masked.2]
  let selected := (bankPairs axes head data).map (fun (h,d) => readWire v h && readWire v d)
  have each : selected = List.ofFn (fun i => (i.val == position.val) && values i) := by
    apply List.ext_getElem
    · simp [selected,bankPairs]
    · intro i h1 h2
      have hi : i < axes.length := by simpa only [List.length_ofFn] using h2
      simp only [selected,bankPairs,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      rw [isHead ⟨i,hi⟩, reads ⟨i,hi⟩]
  have types : selected.any id =
      (bankPairs axes head data).any (fun (h,d) => readWire v h && readWire v d) := List.any_map
  rw [← types,each,any_oneHot_ofFn]

ptime_compile readBankCircuit

end TFNP.BooleanCircuit
