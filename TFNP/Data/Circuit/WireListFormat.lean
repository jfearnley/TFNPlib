import TFNP.Data.Circuit.GateBlock
import PTime.TM.Raw.ListStreaming

/-! # Encoding variable wire inputs with a fixed prefix -/

namespace TFNP.BooleanCircuit

open PTime PTime.Encoding PTime.TM

def boolListGates (ports : List Unit) : List BooleanGate :=
  (List.range ports.length).flatMap (fun i => [.const true,.const true,.const false,.input i]) ++ [.const false]

def wireListFormat (input : List Unit × Bits) : BooleanCircuit :=
  let (ports,head) := input
  gateBlock (ports,head.map .const ++ boolListGates ports)

theorem encodeBoolList_shape (bits : Bits) :
    encodeList encodeBool bits = bits.flatMap (fun b => [true,true,false,b]) ++ [false] := by
  induction bits with
  | nil => simp [encodeList,constructor,encodeNat_zero]
  | cons b rest ih =>
    simp only [encodeList,constructor,encodeNat_one,encodeBool,
      List.flatMap_cons,List.cons_append,List.nil_append,ih]

theorem encodeBoolList_length (bits : Bits) : (encodeList encodeBool bits).length = 4*bits.length+1 := by
  induction bits with
  | nil => simp [encodeList,constructor,encodeNat_zero]
  | cons b rest ih =>
    simp only [encodeList,constructor,encodeNat_one,encodeBool,List.length_append,List.length_cons,List.length_nil,ih]
    omega

theorem wireListFormat_correct (ports : List Unit) (head input : Bits) (width : input.length = ports.length) :
    (wireListFormat (ports,head)).valid = true ∧
      (wireListFormat (ports,head)).eval input = head ++ encodeList encodeBool input := by
  let gates := head.map BooleanGate.const ++ boolListGates ports
  have ready (g : BooleanGate) (present : g ∈ gates) : g.ready ports.length ports.length = true := by
    rcases List.mem_append.mp present with h | h
    · obtain ⟨b,there,rfl⟩ := List.mem_map.mp h
      rfl
    · rcases List.mem_append.mp h with earlier | final
      · obtain ⟨i,inside,group⟩ := List.mem_flatMap.mp earlier
        simp only [List.mem_cons,List.not_mem_nil,or_false] at group
        rcases group with rfl | rfl | rfl | rfl <;> simp only [BooleanGate.ready,decide_eq_true_eq]
        exact List.mem_range.mp inside
      · obtain rfl := List.mem_singleton.mp final
        rfl
  refine ⟨gateBlock_valid _ _ ready,?_⟩
  change (gateBlock (ports,gates)).eval input = _
  rw [gateBlock_eval _ _ _ width ready]
  simp only [gates,boolListGates,List.map_append,List.map_map,List.map_flatMap,List.map_cons,List.map_nil,
    Function.comp_def,BooleanGate.eval]
  change head.map id ++ (((List.range ports.length).flatMap fun i =>
    [true,true,false,readWire input i]) ++ [false]) = _
  have grouped : (List.range ports.length).flatMap (fun i => [true,true,false,readWire input i]) =
      input.flatMap (fun b => [true,true,false,b]) := by
    rw [← width, ← List.flatMap_map (readWire input) (fun b => [true,true,false,b]), readRange]
  rw [List.map_id,grouped,encodeBoolList_shape]

ptime_compile wireListFormat

/-- Output the stored encoding as an ordinary internal list of Booleans. -/
noncomputable def encodeAsBitListCertificate {α : Type} (source : BinaryEncoding α)
    (target : BinaryEncoding Bits)
    (agrees : ∀ w, target.encode w = encodeList encodeBool w) :
    @Certificate α (fun _ => Bits) source (fun _ => target) source.encode :=
  (Raw.serializeBoolList target agrees).comp (Raw.encodedOutput (Certificate.identity source))

end TFNP.BooleanCircuit
