import TFNP.Data.Circuit.GateBlock
import TFNP.Data.Circuit.Parallel

/-!
# Updating a bank of Boolean wires through a write mask

A cell keeps its old value unless both the write-enable bit and its
head bit are set. Every selected cell receives the supplied new value.
-/

namespace TFNP.BooleanCircuit

def maskedWrite (input : List Unit × Nat × Nat × List (Nat × Nat)) : BooleanCircuit :=
  let (ports,enable,value,cells) := input
  let masks := gateBlock (ports,cells.map fun (head,_) => .and enable head)
  let extended := (identityFor ports).parallel masks
  let nextPorts := ports ++ cells.map fun _ => ()
  let updated := cells.zipIdx.map fun ((_,old),i) => BooleanGate.select (ports.length+i) value old
  extended.plug (gateBlock (nextPorts,updated))

theorem maskedWrite_correct (ports : List Unit) (enable value : Nat) (cells : List (Nat × Nat))
    (bits : Bits) (width : bits.length = ports.length) (enableReady : enable < ports.length)
    (valueReady : value < ports.length) (bounded : ∀ c ∈ cells, c.1 < ports.length ∧ c.2 < ports.length) :
    (maskedWrite (ports,enable,value,cells)).valid = true ∧
      (maskedWrite (ports,enable,value,cells)).eval bits =
        cells.map (fun (head,old) =>
          if readWire bits enable && readWire bits head then readWire bits value else readWire bits old) := by
  let masks := cells.map (fun (head,_) => BooleanGate.and enable head)
  let extended := (identityFor ports).parallel (gateBlock (ports,masks))
  let maskBits := cells.map fun (head,_) => readWire bits enable && readWire bits head
  let nextPorts := ports ++ cells.map fun _ => ()
  let updated := cells.zipIdx.map fun ((_,old),i) => BooleanGate.select (ports.length+i) value old
  have masksReady (g : BooleanGate) (member : g ∈ masks) :
      g.ready ports.length ports.length = true := by
    obtain ⟨⟨head,old⟩,here,rfl⟩ := List.mem_map.mp member
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨enableReady,(bounded _ here).1⟩
  have correct := parallel_correct (identityFor ports) (gateBlock (ports,masks)) bits
    (identityFor_valid ports) (gateBlock_valid ports masks masksReady) rfl width
  have shape : (bits ++ maskBits).length = nextPorts.length := by
    simp only [nextPorts,maskBits,List.length_append,List.length_map,width]
  have evalExtended : extended.eval bits = bits ++ maskBits := by
    rw [correct.2, identityFor_eval _ _ width, gateBlock_eval _ _ _ width masksReady]
    simp only [masks,List.map_map,Function.comp_def,BooleanGate.eval,readWire,maskBits]
  have updatedReady (g : BooleanGate) (member : g ∈ updated) :
      g.ready nextPorts.length nextPorts.length = true := by
    obtain ⟨⟨⟨head,old⟩,i⟩,here,rfl⟩ := List.mem_map.mp member
    obtain ⟨inside,element⟩ := List.mem_zipIdx' here
    have inCells : (head,old) ∈ cells := element ▸ List.getElem_mem inside
    have oldReady := (bounded _ inCells).2
    simp only [BooleanGate.ready, Bool.and_eq_true, decide_eq_true_eq,nextPorts,
      List.length_append,List.length_map]
    omega
  have connect : extended.outputWidth = (gateBlock (nextPorts,updated)).inputWidth := by
    rw [← eval_length extended bits, evalExtended]
    exact shape
  refine ⟨valid_plug _ _ correct.1 (gateBlock_valid _ _ updatedReady) connect,?_⟩
  change (extended.plug (gateBlock (nextPorts,updated))).eval bits = _
  rw [eval_plug _ _ _ correct.1 (gateBlock_valid _ _ updatedReady) connect,evalExtended,
    gateBlock_eval _ _ _ shape updatedReady]
  apply List.ext_getElem
  · simp only [updated,List.length_map,List.length_zipIdx]
  · intro i atUpdated atOld
    have inside : i < cells.length := by simpa only [List.length_map] using atOld
    have oldReady := (bounded _ (List.getElem_mem inside)).2
    simp only [updated, List.getElem_map,List.getElem_zipIdx,Nat.zero_add,BooleanGate.eval]
    change (if readWire (bits++maskBits) (ports.length+i) then
      readWire (bits++maskBits) value else readWire (bits++maskBits) cells[i].2) = _
    rw [readWire_append_lt bits maskBits value (width.symm ▸ valueReady),
      readWire_append_lt bits maskBits cells[i].2 (width.symm ▸ oldReady),← width, readWire_append_add]
    have maskedIndex : i < maskBits.length := by simpa only [maskBits,List.length_map] using inside
    have cond : readWire maskBits i = (readWire bits enable && readWire bits cells[i].1) := by
      rw [readWire, List.getElem?_eq_getElem maskedIndex,Option.getD_some]
      simp only [maskBits,List.getElem_map]
    rw [cond]

ptime_compile maskedWrite

end TFNP.BooleanCircuit
