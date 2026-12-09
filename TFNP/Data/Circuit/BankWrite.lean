import TFNP.Data.Circuit.BankRead
import TFNP.Data.Circuit.MaskedWrite

/-! # Writing a positional bank inside a configuration -/

namespace TFNP.BooleanCircuit

def writeBankCircuit (input : List Unit × List Unit × Nat × Nat × Nat × Nat) : BooleanCircuit :=
  let (ports,axes,head,data,enable,value) := input
  maskedWrite (ports,enable,value,bankPairs axes head data)

theorem writeBankCircuit_correct {n : Nat} (ports axes : List Unit) (head data enable value : Nat)
    (size : axes.length = n) (bits : Bits) (width : bits.length = ports.length)
    (headBound : head+n ≤ ports.length) (dataBound : data+n ≤ ports.length)
    (enableFits : enable < ports.length) (valueFits : value < ports.length)
    (headValues dataValues : Fin n → Bool)
    (readsHead : ∀ i : Fin n, readWire bits (head+i.val) = headValues i)
    (readsData : ∀ i : Fin n, readWire bits (data+i.val) = dataValues i) :
    (writeBankCircuit (ports,axes,head,data,enable,value)).valid = true ∧
      (writeBankCircuit (ports,axes,head,data,enable,value)).eval bits =
        List.ofFn (fun i => if readWire bits enable && headValues i
          then readWire bits value else dataValues i) := by
  have bound (pin : Nat × Nat) (inPairs : pin ∈ bankPairs axes head data) :
      pin.1 < ports.length ∧ pin.2 < ports.length := by
    obtain ⟨i,there,rfl⟩ := List.mem_map.mp inPairs
    have inside : i < n := size ▸ List.mem_range.mp there
    exact ⟨(Nat.add_lt_add_left inside _).trans_le headBound,(Nat.add_lt_add_left inside _).trans_le dataBound⟩
  have updated := maskedWrite_correct ports enable value (bankPairs axes head data) bits width enableFits valueFits bound
  refine ⟨updated.1,?_⟩
  rw [writeBankCircuit,updated.2]
  apply List.ext_getElem
  · simp [bankPairs,size]
  · intro i left right
    have hi : i < n := by simpa only [List.length_ofFn] using right
    simp only [bankPairs,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    rw [readsHead ⟨i,hi⟩,readsData ⟨i,hi⟩]

ptime_compile writeBankCircuit

end TFNP.BooleanCircuit
