import TFNP.Reductions.EndOfLineToStrongSperner.CompactFoldLabel
import TFNP.Problems.StrongSperner

/-! # Read StrongSperner's eight-port thermometer blocks -/

namespace TFNP.PlanarPath

open PTime.Encoding

def thermometerLengths (wires : Bits) : List Nat :=
  (List.range (wires.length/8)).map (fun i => ((wires.drop (8*i)).take 8).countP id)

def labelArity (x : EndOfLine.Instance) : Nat :=
  let d := (axisFoldSchedule (refinementSide x)).2.length
  d+d+2

theorem thermometerLengths_length (wires : Bits) : (thermometerLengths wires).length = wires.length/8 := by
  simp [thermometerLengths]

private theorem thermometerLengths_cons (head tail : Bits) (width : head.length = 8) :
    thermometerLengths (head++tail) = head.countP id :: thermometerLengths tail := by
  unfold thermometerLengths
  have blocks : (head++tail).length/8 = tail.length/8+1 := by rw [List.length_append,width]; omega
  simp only [blocks,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,List.drop_zero]
  have take : (head++tail).take 8 = head := by rw [← width,List.take_left]
  rw [take]
  congr 1
  apply List.map_congr_left
  intro i _
  change ((((head++tail).drop (8*(i+1))).take 8).countP id) = _
  rw [show 8*(i+1) = head.length+8*i by omega,List.drop_length_add_append]

theorem thermometerLengths_point (g : StrongSperner.Instance) (p : StrongSperner.Point)
    (side : g.side.length = 8) (inside : ∀ coord ∈ p, coord.length < 8) :
    thermometerLengths (p.flatMap g.thermometer) = p.map List.length := by
  induction p with
  | nil => simp [thermometerLengths]
  | cons head rest ih =>
    have width : (g.thermometer head).length = 8 := by simp [StrongSperner.Instance.thermometer,side]
    have possible := inside head (List.mem_cons_self ..)
    have count : (g.thermometer head).countP id = head.length := by
      rw [StrongSperner.Instance.thermometer,side]
      generalize head.length = n at possible ⊢
      have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [List.flatMap_cons,thermometerLengths_cons _ _ width,count,
      ih (fun c member => inside c (List.mem_cons_of_mem _ member)),List.map_cons]

abbrev LabelWireInput := EndOfLine.Instance × Bits

def labelCoordinates (input : LabelWireInput) : EndOfLine.Instance × List Nat :=
  (input.1,thermometerLengths input.2)

def foldedWireLabel (input : LabelWireInput) : Bits := compactFoldedPathLabel (labelCoordinates input)

theorem foldedWireLabel_length (x : EndOfLine.Instance) (wires : Bits) (width : wires.length = 8*labelArity x) :
    (foldedWireLabel (x,wires)).length = labelArity x := by
  let steps := (axisFoldSchedule (refinementSide x)).2
  have depth : (thermometerLengths wires).length = steps.length+steps.length+2 := by
    rw [thermometerLengths_length,width,labelArity]
    change (8*(steps.length+steps.length+2))/8 = _
    omega
  change (compactFoldedPathLabel (x,thermometerLengths wires)).length = _
  have enough : steps.length+steps.length ≤ (thermometerLengths wires).length := by omega
  rw [compactFoldedPathLabel_eq x _ enough,foldedPathLabel_read x _ enough]
  simp only [List.length_map,axisOrder_length,planarAxes,List.length_cons,List.length_nil]
  change steps.length + (steps.length + (0 + 1 + 1)) = steps.length + steps.length + 2
  omega

end TFNP.PlanarPath
