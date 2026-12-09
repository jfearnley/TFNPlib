import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.MeteredStart
import TFNP.Reductions.EndOfLineToStrongSperner.IndexedLine

/-!
# Ranked addresses for metered vertices

Put every rank in a separate address block. Within a block, the binary
vertex and a tag identify either an original vertex or a subdivision point.
The decoder checks the rank of an original vertex against its circuit.
-/

namespace TFNP.MeteredSubdivision

open PlanarPath Kuhn

def meteredStride (x : EndOfPotentialLine.Instance) : Nat := 2 * vertexCount x.line

def meteredSlot : Vertex Bits → Nat
  | .original bits => 2 * readSlot bits
  | .between bits _ => 2 * readSlot bits + 1

def meteredAddress (x : EndOfPotentialLine.Instance) (v : Vertex Bits) : Nat :=
  meteredStride x * (EndOfPotentialLine.meteredGraph x).potential v + meteredSlot v

def readMeteredAddress (x : EndOfPotentialLine.Instance) (n : Nat) : Option (Vertex Bits) :=
  let bits := bitsAt x.line ((n % meteredStride x)/2)
  let rank := n / meteredStride x
  if n % 2 == 1 then some (.between bits rank)
  else if x.value bits == rank then some (.original bits) else none

private theorem meteredStride_pos (x : EndOfPotentialLine.Instance) : 0 < meteredStride x := by
  rw [meteredStride,vertexCount_eq]
  exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

theorem meteredSlot_fits (x : EndOfPotentialLine.Instance) (v : Vertex Bits)
    (width : (EndOfPotentialLine.vertexWires v).length = x.line.successor.inputWidth) : meteredSlot v < meteredStride x := by
  cases v with
  | original bits =>
    have small := readSlot_bound x.line bits width
    change 2*readSlot bits < 2*vertexCount x.line
    omega
  | between bits rank =>
    have small := readSlot_bound x.line bits width
    change 2*readSlot bits+1 < 2*vertexCount x.line
    omega

private theorem meteredAddress_div (x : EndOfPotentialLine.Instance) (v : Vertex Bits)
    (width : (EndOfPotentialLine.vertexWires v).length = x.line.successor.inputWidth) :
    meteredAddress x v / meteredStride x = (EndOfPotentialLine.meteredGraph x).potential v := by
  rw [meteredAddress,Nat.mul_add_div (meteredStride_pos x),Nat.div_eq_of_lt (meteredSlot_fits x v width),Nat.add_zero]

private theorem meteredAddress_mod (x : EndOfPotentialLine.Instance) (v : Vertex Bits)
    (width : (EndOfPotentialLine.vertexWires v).length = x.line.successor.inputWidth) :
    meteredAddress x v % meteredStride x = meteredSlot v := by
  rw [meteredAddress,Nat.mul_add_mod,Nat.mod_eq_of_lt (meteredSlot_fits x v width)]

theorem readMeteredAddress_address (x : EndOfPotentialLine.Instance) (v : Vertex Bits)
    (width : (EndOfPotentialLine.vertexWires v).length = x.line.successor.inputWidth) :
    readMeteredAddress x (meteredAddress x v) = some v := by
  unfold readMeteredAddress
  rw [meteredAddress_div x v width,meteredAddress_mod x v width]
  have low : meteredAddress x v % 2 = meteredSlot v % 2 := by
    rw [meteredAddress,meteredStride,Nat.mul_assoc,Nat.mul_add_mod]
  cases v with
  | original bits =>
    have quotient : meteredSlot (.original bits) / 2 = readSlot bits := by change 2*readSlot bits/2 = _; omega
    have tag : meteredSlot (.original bits) % 2 = 0 := by change (2*readSlot bits)%2 = 0; omega
    rw [quotient,bitsAt_read x.line bits width,low,tag]
    change (if (x.value bits == x.value bits) then some (Vertex.original bits) else none) = some (Vertex.original bits)
    simp
  | between bits rank =>
    have quotient : meteredSlot (.between bits rank) / 2 = readSlot bits := by
      change (2*readSlot bits+1)/2 = _; omega
    have tag : meteredSlot (.between bits rank) % 2 = 1 := by change (2*readSlot bits+1)%2 = 1; omega
    rw [quotient,bitsAt_read x.line bits width,low,tag]
    rfl

theorem readMeteredAddress_sound (x : EndOfPotentialLine.Instance) (n : Nat) (v : Vertex Bits)
    (seen : readMeteredAddress x n = some v) :
    meteredAddress x v = n ∧ (EndOfPotentialLine.vertexWires v).length = x.line.successor.inputWidth := by
  let m := meteredStride x
  let key := (n % m)/2
  let bits := bitsAt x.line key
  let rank := n/m
  have part : n % m < m := Nat.mod_lt _ (meteredStride_pos x)
  have bound : key < vertexCount x.line := by
    change n % m / 2 < vertexCount x.line
    change n % m < 2*vertexCount x.line at part
    omega
  have read : readSlot bits = key := read_bitsAt x.line key bound
  have parity : (n % m) % 2 = n % 2 := Nat.mod_mod_of_dvd _ ⟨vertexCount x.line,rfl⟩
  have decomposition : n % m + m*rank = n := Nat.mod_add_div _ _
  have slot : n%2 + 2*key = n%m := by rw [← parity]; exact Nat.mod_add_div _ _
  change (if n%2 == 1 then some (Vertex.between bits rank)
    else if x.value bits == rank then some (Vertex.original bits) else none) = some v at seen
  by_cases odd : n%2 = 1
  · simp only [odd,beq_self_eq_true,↓reduceIte,Option.some.injEq] at seen
    subst v
    refine ⟨?_,bitsAt_width _ _⟩
    change m*rank+(2*readSlot bits+1) = n
    rw [read,show 2*key+1 = n%m by omega]
    omega
  · have even : n%2 = 0 := by omega
    simp only [beq_iff_eq,ite_eq_right odd] at seen
    by_cases ready : x.value bits = rank
    · simp only [ite_eq_left ready,Option.some.injEq] at seen
      subst v
      refine ⟨?_,bitsAt_width _ _⟩
      change m*x.value bits+2*readSlot bits = n
      rw [ready,read,show 2*key = n%m by omega]
      omega
    · simp only [ite_eq_right ready,reduceCtorEq] at seen

theorem meteredAddress_injective (x : EndOfPotentialLine.Instance) (a b : Vertex Bits)
    (aw : (EndOfPotentialLine.vertexWires a).length = x.line.successor.inputWidth)
    (bw : (EndOfPotentialLine.vertexWires b).length = x.line.successor.inputWidth)
    (same : meteredAddress x a = meteredAddress x b) : a = b := by
  have recovered := congrArg (readMeteredAddress x) same
  rw [readMeteredAddress_address x a aw,readMeteredAddress_address x b bw] at recovered
  exact Option.some.inj recovered

theorem meteredAddress_rises (x : EndOfPotentialLine.Instance) (a b : Vertex Bits)
    (width : (EndOfPotentialLine.vertexWires a).length = x.line.successor.inputWidth)
    (edge : (EndOfPotentialLine.meteredGraph x).next a = some b) : meteredAddress x a < meteredAddress x b := by
  have rise := EndOfPotentialLine.meteredGraph_next_distance x a b edge
  have low := meteredSlot_fits x a width
  unfold meteredAddress
  rw [rise,Nat.mul_add,Nat.mul_one]
  omega

theorem meteredAddress_start (x : EndOfPotentialLine.Instance) (valid : x.valid = true) :
    meteredAddress x (.original x.line.zero) = 0 := by
  have start := valid
  simp only [EndOfPotentialLine.Instance.valid,Bool.and_eq_true,beq_iff_eq] at start
  have zeroSmall : 0 < vertexCount x.line := vertexCount_eq x.line ▸ Nat.two_pow_pos _
  have zeroWire : readSlot x.line.zero = 0 := by rw [← bitsAt_zero,read_bitsAt _ _ zeroSmall]
  change meteredStride x*x.value x.line.zero+2*readSlot x.line.zero = 0
  rw [start.2,zeroWire,Nat.mul_zero,Nat.mul_zero,Nat.zero_add]

end TFNP.MeteredSubdivision
