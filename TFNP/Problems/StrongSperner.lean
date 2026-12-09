import TFNP.Data.Circuit.Boolean
import TFNP.Data.RationalOrder

/-!
# StrongSperner on a unary grid

Grid side and dimension are explicit lists. Coordinates are zero-based
unary counts. The labeling circuit receives one thermometer-encoded block
per coordinate, and evaluation enforces the boundary labels on the two
faces of each coordinate.

A witness lists up to twice the dimension many points within distance one
in the sup norm. It must exhibit both signs in every coordinate. This
allows the two witnesses per coordinate obtained by selecting each required
sign from a sign-covering cell.

## References

Deligkas, Fearnley, Hollender and Melissourgos give the boundary and
sign-covering conditions in Definition 2 and use unary coordinates in
§3.2 of [Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSperner

open PTime PTime.Encoding

abbrev Point := List (List Unit)

structure Instance where
  side : List Unit
  axes : List Unit
  labeling : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | points (vertices : List Point)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding pointEncoding : Point
ptime_encoding pointListEncoding : List Point
ptime_encoding checkInputEncoding : Instance × Answer
ptime_encoding signListsEncoding : List Bits

def Instance.valid (x : Instance) : Bool :=
  2 ≤ x.side.length && 0 < x.axes.length && x.labeling.valid &&
    x.labeling.inputWidth == x.axes.length * x.side.length &&
    x.labeling.outputWidth == x.axes.length

def Instance.validPoint (x : Instance) (p : Point) : Bool :=
  p.length == x.axes.length && p.all (fun coord => coord.length < x.side.length)

def Instance.thermometer (x : Instance) (coord : List Unit) : Bits :=
  (List.range x.side.length).map (fun i => i < coord.length)

def Instance.signs (x : Instance) (p : Point) : Bits :=
  let output := x.labeling.eval (p.flatMap x.thermometer)
  (List.range x.axes.length).map fun i =>
    let coordinate := (p[i]?.getD []).length
    if coordinate == 0 then true
    else if coordinate + 1 == x.side.length then false
    else output[i]?.getD false

def close (p q : Point) : Bool :=
  (p.zip q).all fun (a, b) => a.length ≤ b.length + 1 && b.length ≤ a.length + 1

def covers (axes : List Unit) (signs : List Bits) : Bool :=
  (List.range axes.length).all fun i =>
    signs.any (fun label => label[i]?.getD false) &&
    signs.any (fun label => !(label[i]?.getD false))

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .points ps) =>
    x.valid && ps.length ≤ 2 * x.axes.length && ps.all x.validPoint &&
    ps.all (fun p => ps.all (close p)) && covers x.axes (ps.map x.signs)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem instance_size (x : Instance) :
    x.side.length ≤ (Instance.binaryEncoding.encode x).length ∧
    x.axes.length ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨side, axes, label⟩
  change side.length ≤ (constructor 0 (unitPortsEncoding.encode side ++
    (unitPortsEncoding.encode axes ++ (BooleanCircuit.binaryEncoding.encode label ++ [])))).length ∧ _
  have bounds (p : List Unit) : (unitPortsEncoding.encode p).length = 4 * p.length + 1 := by
    rw [BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
  constructor
  · simp only [constructor, List.length_append, bounds]
    omega
  · change axes.length ≤ (constructor 0 (unitPortsEncoding.encode side ++
      (unitPortsEncoding.encode axes ++ (BooleanCircuit.binaryEncoding.encode label ++ [])))).length
    simp only [constructor, List.length_append, bounds]
    omega

private theorem point_size (side : Nat) (p : Point)
    (bounds : ∀ c ∈ p, c.length ≤ side) :
    (pointEncoding.encode p).length ≤ p.length * (4 * side + 4) + 1 := by
  induction p with
  | nil =>
    change (constructor 0 []).length ≤ _
    simp [constructor, encodeNat_zero]
  | cons coordinate rest ih =>
    have cBound := bounds coordinate (List.mem_cons_self ..)
    have tail := ih (fun c h => bounds c (List.mem_cons_of_mem _ h))
    change (constructor 1
      (unitPortsEncoding.encode coordinate ++ (pointEncoding.encode rest ++ []))).length ≤ _
    rw [show unitPortsEncoding.encode coordinate = encodeList encodeUnit coordinate from
      BooleanCircuit.unitList_encode coordinate]
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, BooleanCircuit.encodeUnitList_length, Nat.add_mul, Nat.one_mul]
    omega

private theorem points_size (x : Instance) (ps : List Point)
    (bounds : ∀ p ∈ ps, x.validPoint p = true) :
    (pointListEncoding.encode ps).length ≤
      ps.length * (x.axes.length * (4 * x.side.length + 4) + 4) + 1 := by
  induction ps with
  | nil =>
    change (constructor 0 []).length ≤ _
    simp [constructor, encodeNat_zero]
  | cons point rest ih =>
    have hp := bounds point (List.mem_cons_self ..)
    simp only [Instance.validPoint, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hp
    have hPoint := point_size x.side.length point (fun c hc => (hp.2 _ hc).le)
    have hTail := ih (fun p hp => bounds p (List.mem_cons_of_mem _ hp))
    rw [hp.1] at hPoint
    change (constructor 1 (pointEncoding.encode point ++ (pointListEncoding.encode rest ++ []))).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil, Nat.add_mul, Nat.one_mul]
    omega

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 20 3).eval (Instance.binaryEncoding.encode x).length := by
  let n := (Instance.binaryEncoding.encode x).length + 1
  obtain ⟨sideSize, axesSize⟩ := instance_size x
  have hn : 1 ≤ n := by simp [n]
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ 20 * n^3
    have positive := Nat.one_le_pow 3 n hn
    simp only [constructor, encodeNat_zero, List.append_nil, List.length_cons, List.length_nil]
    omega
  | points ps =>
    simp only [IsSolution, check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have len : ps.length ≤ 2 * n := by
      have count := h.1.1.1.2
      dsimp [n]
      omega
    have perPoint : x.axes.length * (4 * x.side.length + 4) ≤ 4 * n^2 := by
      have left : x.axes.length ≤ n := axesSize.trans (Nat.le_succ _)
      have right : 4 * x.side.length + 4 ≤ 4 * n := by dsimp [n]; omega
      calc
        _ ≤ n * (4 * n) := Nat.mul_le_mul left right
        _ = _ := by ring
    have overhead : x.axes.length * (4 * x.side.length + 4) + 4 ≤ 8 * n^2 := by
      have := Nat.one_le_pow 2 n hn
      omega
    have count := Nat.mul_le_mul len overhead
    have volume : 2 * n * (8 * n^2) = 16 * n^3 := by ring
    rw [volume] at count
    have payload := points_size x ps h.1.1.2
    have positive := Nat.one_le_pow 3 n hn
    change (constructor 1 (pointListEncoding.encode ps ++ [])).length ≤ 20 * n^3
    simp only [constructor, List.append_nil, List.length_append, encodeNat_one, List.length_cons,
      List.length_nil]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨20, 3⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.StrongSperner

namespace TFNP

def strongSperner : FNPProblem := ⟨StrongSperner.problem, ⟨StrongSperner.verifier⟩⟩

end TFNP
