import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.EncodedGraph
import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.FiniteNetwork

/-! # Store a legal network vertex in five fixed-width binary slots -/

namespace TFNP.PathCompression

open PlanarPath Kuhn

def networkTicks (x : Source) : List Unit :=
  [(),(),()] ++ x.1.successor.inputs ++ x.2.successor.inputs ++ x.1.potential.outputs.map (fun _ => ())

def networkSlots : List Unit := [(),(),(),(),()]

def networkWireAxes (x : Source) : List Unit := networkSlots.flatMap fun _ => networkTicks x

private theorem dagCount_eq (x : Source) : dagVertexCount x.1 = 2^x.1.successor.inputWidth :=
  vertexCount_eq (dagIndexing x.1)

private theorem network_width_fits (x : Source) :
    2^x.1.successor.inputWidth * 2^x.2.successor.inputWidth < 2^(networkTicks x).length := by
  have ticks : (networkTicks x).length = x.1.successor.inputWidth+x.2.successor.inputWidth+(3+x.1.potential.outputs.length) := by
    simp only [networkTicks,BooleanCircuit.inputWidth,List.length_append,List.length_map,List.length_cons,List.length_nil]
    omega
  rw [← pow_add,ticks]
  apply Nat.pow_lt_pow_right (by decide)
  omega

theorem stageRowBound (x : Source) :
    lineHoles x.2+dagLength (lineHoles x.2) (dagVertexCount x.1) < 2^(networkTicks x).length := by
  let h := lineHoles x.2
  let n := dagVertexCount x.1
  have one : 0 < n := by unfold n; rw [dagCount_eq]; exact Nat.two_pow_pos _
  have row : h+dagLength h n = h*n := by
    unfold dagLength
    rw [Nat.add_comm,← Nat.mul_succ,show (n-1).succ = n by omega]
  have holes : h ≤ 2^x.2.successor.inputWidth := by
    unfold h lineHoles
    rw [vertexCount_eq]
    exact Nat.sub_le ..
  have nEq : n = 2^x.1.successor.inputWidth := dagCount_eq x
  change h+dagLength h n < _
  rw [row,nEq]
  have bound := Nat.mul_le_mul_right (2^x.1.successor.inputWidth) holes
  rw [Nat.mul_comm (2^x.2.successor.inputWidth)] at bound
  exact bound.trans_lt (network_width_fits x)

def networkFields (x : Source) (v : FiniteNode x) : List Nat :=
  match v.val with
  | .start => [0,0,0,0,0]
  | .forward copy point => [1,copy.val,point.owner.val,point.address.row,point.address.column]
  | .reverse copy point => [2,copy.val,point.owner.val,point.address.row,point.address.column]

theorem networkFields_length (x : Source) (v : FiniteNode x) :
    (networkFields x v).length = networkSlots.length := by
  rcases v with ⟨v,_⟩
  cases v <;> rfl

private theorem networkFields_fits (x : Source) (v : FiniteNode x) (k : Nat) (present : k ∈ networkFields x v) :
    k < 2^(networkTicks x).length := by
  have width : 3 ≤ (networkTicks x).length := by simp [networkTicks]
  have numeral (k : Nat) (tiny : k < 8) : k < 2^(networkTicks x).length :=
    tiny.trans_le (Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) width)
  have countD := dagCount_eq x
  have positiveD : 1 ≤ 2^x.1.successor.inputWidth := Nat.two_pow_pos _
  have positiveL : 1 ≤ 2^x.2.successor.inputWidth := Nat.two_pow_pos _
  have dagWidth : dagVertexCount x.1 < 2^(networkTicks x).length := by
    rw [countD]
    exact (le_mul_of_one_le_right' positiveL).trans_lt (network_width_fits x)
  have lineWidth : lineHoles x.2 < 2^(networkTicks x).length := by
    have holes : lineHoles x.2 ≤ 2^x.2.successor.inputWidth := by unfold lineHoles; rw [vertexCount_eq]; exact Nat.sub_le ..
    exact (holes.trans (le_mul_of_one_le_left' positiveD)).trans_lt (network_width_fits x)
  have gridWidth := stageRowBound x
  rcases v with ⟨v,legal⟩
  cases v with
  | start =>
    have ki : k = 0 := by simpa [networkFields] using present
    exact numeral k (by omega)
  | forward copy point | reverse copy point =>
    have address : point.address.inGrid (lineHoles x.2) (dagLength (lineHoles x.2) (dagVertexCount x.1)) := legal
    have rowBound := address.2
    have colBound := address.1
    simp only [networkFields,List.mem_cons,List.mem_nil_iff,or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl
    · exact numeral _ (by decide)
    · exact copy.isLt.trans lineWidth
    · exact point.owner.isLt.trans dagWidth
    · omega
    · omega

def networkEncode (x : Source) (v : FiniteNode x) : Bits :=
  encodeSlots (networkTicks x).length (networkFields x v)

def networkOfFields (x : Source) : List Nat → Option (FiniteNode x)
  | [tag,copy,owner,row,column] =>
    if tag = 0 ∧ copy = 0 ∧ owner = 0 ∧ row = 0 ∧ column = 0 then some (finiteRoot x)
    else if h : copy < lineHoles x.2 ∧ owner < dagVertexCount x.1 ∧
        column ≤ dagLength (lineHoles x.2) (dagVertexCount x.1) ∧
        row < lineHoles x.2+(dagLength (lineHoles x.2) (dagVertexCount x.1)-column) then
      let p : DagPoint (dagVertexCount x.1) := ⟨⟨owner,h.2.1⟩,⟨row,column⟩⟩
      if tag = 1 then some ⟨.forward ⟨copy,h.1⟩ p,h.2.2⟩
      else if tag = 2 then some ⟨.reverse ⟨copy,h.1⟩ p,h.2.2⟩ else none
    else none
  | _ => none

theorem networkFields_decode (x : Source) (v : FiniteNode x) : networkOfFields x (networkFields x v) = some v := by
  rcases v with ⟨v,legal⟩
  cases v with
  | start => rfl
  | forward copy point | reverse copy point =>
    rcases point with ⟨owner,⟨row,column⟩⟩
    have inside : copy.val < lineHoles x.2 ∧ owner.val < dagVertexCount x.1 ∧
        (ColumnPoint.mk row column).inGrid (lineHoles x.2) (dagLength (lineHoles x.2) (dagVertexCount x.1)) :=
      ⟨copy.isLt,owner.isLt,legal⟩
    unfold ColumnPoint.inGrid at inside
    simp [networkFields,networkOfFields,inside]

def networkDecode (x : Source) (wires : Bits) : Option (FiniteNode x) :=
  (networkOfFields x (decodeSlots (networkTicks x).length networkSlots.length wires)).filter
    fun node => networkEncode x node == wires

theorem networkDecode_encode (x : Source) (v : FiniteNode x) : networkDecode x (networkEncode x v) = some v := by
  unfold networkDecode
  have seen := decodeSlots_encodeSlots (networkTicks x).length (networkFields x v) (networkFields_fits x v)
  rw [networkFields_length] at seen
  change (networkOfFields x (decodeSlots (networkTicks x).length networkSlots.length
    (encodeSlots (networkTicks x).length (networkFields x v)))).filter _ = some v
  simp [seen,networkFields_decode]

theorem networkEncode_length (x : Source) (v : FiniteNode x) :
    (networkEncode x v).length = (networkWireAxes x).length := by
  rw [networkEncode,encodeSlots_length,networkFields_length]
  simp [networkSlots,networkWireAxes]
  omega

theorem networkDecode_canonical (x : Source) (wires : Bits) (v : FiniteNode x)
    (decoded : networkDecode x wires = some v) : networkEncode x v = wires := by
  have seen := Option.filter_eq_some_iff.mp decoded
  exact beq_iff_eq.mp seen.2

def networkRepresentation (x : Source) : EncodedGraph.Representation (FiniteNode x) :=
  ⟨(networkWireAxes x).length,networkEncode x,networkDecode x,networkEncode_length x,
    networkDecode_encode x, networkDecode_canonical x⟩

end TFNP.PathCompression
