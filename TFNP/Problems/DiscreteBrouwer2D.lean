import TFNP.Data.Circuit.WireListFormat

/-!
# Two-dimensional discrete Brouwer

The circuit labels the interior of a square grid of side `2^n`. Coordinates
are little-endian `n`-bit words. The boundary is colored by the verifier.
A solution is the lower-left corner of a unit square containing all three
colors. An ill-formed circuit has a separate violation answer.

## References

Chen and Deng, [On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/).
Deligkas, Fearnley and Savani, Definition 3 of
[Path Polymatrix Games are PPAD-hard](https://arxiv.org/abs/2002.12119v2).
-/

namespace TFNP.DiscreteBrouwer2D

open PTime PTime.Encoding

inductive Color where
  | north
  | east
  | southwest
  deriving Repr, DecidableEq, BEq, ReflBEq, LawfulBEq, BinaryEncoding

structure Point where
  x : Bits
  y : Bits
  deriving Repr, DecidableEq, BinaryEncoding

structure Instance where
  axis : List Unit
  coloring : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | square (corner : Point)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.valid (g : Instance) : Bool :=
  0 < g.axis.length && g.coloring.valid &&
    g.coloring.inputWidth == 2 * g.axis.length && g.coloring.outputWidth == 2

/-- Increment a little-endian word, wrapping at its fixed width. -/
def next : Bits → Bits
  | [] => []
  | false :: tail => true :: tail
  | true :: tail => false :: next tail

def corners (p : Point) : List Point :=
  let x := next p.x
  let y := next p.y
  [p, ⟨x, p.y⟩, ⟨p.x, y⟩, ⟨x, y⟩]

/-- Boundary rules also specify the colors at the four corners. On the
interior, two bits select a color, with the first bit taking priority. -/
def Instance.color (g : Instance) (p : Point) : Color :=
  if p.y.all (! ·) then .north
  else if p.x.all (! ·) then .east
  else if p.x.all id || p.y.all id then .southwest
  else
    let output := g.coloring.eval (p.x ++ p.y)
    if output[0]?.getD false then .north
    else if output[1]?.getD false then .east
    else .southwest

def hasAllColors (colors : List Color) : Bool :=
  colors.contains .north && colors.contains .east && colors.contains .southwest

def check : Instance × Answer → Bool
  | (g, .invalidInstance) => !g.valid
  | (g, .square p) =>
    g.valid && p.x.length == g.axis.length && p.y.length == g.axis.length &&
      !p.x.all id && !p.y.all id && hasAllColors ((corners p).map g.color)

def IsSolution (g : Instance) (a : Answer) : Prop := check (g, a) = true

private theorem axis_le_size (g : Instance) :
    g.axis.length ≤ (Instance.binaryEncoding.encode g).length := by
  change g.axis.length ≤ (constructor 0 (unitPortsEncoding.encode g.axis ++
    (BooleanCircuit.binaryEncoding.encode g.coloring ++ []))).length
  rw [BooleanCircuit.unitList_encode]
  simp only [constructor, encodeNat_zero, List.append_nil, List.length_append, List.length_cons,
    List.length_nil, BooleanCircuit.encodeUnitList_length]
  omega

theorem vertexEncoding_eq (bits : Bits) : vertexEncoding.encode bits = encodeList encodeBool bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    change constructor 1 (encodeBool b ++ (vertexEncoding.encode tail ++ [])) = _
    rw [ih, List.append_nil]
    rfl

private theorem answer_length (g : Instance) (a : Answer) (accepted : IsSolution g a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 8 1).eval (Instance.binaryEncoding.encode g).length := by
  have width := axis_le_size g
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ 8 * ((Instance.binaryEncoding.encode g).length + 1)^1
    simp [constructor, encodeNat_zero]
    omega
  | square p =>
    have tests := accepted
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at tests
    have xWidth := tests.1.1.1.1.2
    have yWidth := tests.1.1.1.2
    change (constructor 1 (constructor 0 (vertexEncoding.encode p.x ++
      (vertexEncoding.encode p.y ++ [])) ++ [])).length ≤
      8 * ((Instance.binaryEncoding.encode g).length + 1)^1
    rw [vertexEncoding_eq, vertexEncoding_eq]
    simp only [constructor, encodeNat_zero, encodeNat_one, List.append_nil, List.length_append,
      List.length_cons, List.length_nil, BooleanCircuit.encodeBoolList_length, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨8, 1⟩
  answer_length_le := answer_length

end TFNP.DiscreteBrouwer2D
