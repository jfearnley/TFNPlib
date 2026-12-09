import TFNP.Reductions.LinearFixpointToEndOfLine.SolveDenseRegion
import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram

/-! # Polynomial-size parameters for dense-region recovery -/

namespace TFNP.LinearSystem

open RationalCircuit LinearFixpoint

def circuitFieldTicks (c : Circuit) : List Unit :=
  let block := measureTicks c ++ [(),(),(),(),(),(),(),()]
  block ++ block ++ block ++ [(),()]

@[simp] theorem circuitFieldTicks_length (c : Circuit) :
    (circuitFieldTicks c).length = CircuitRegionBounds.fieldWidth c := by
  simp only [circuitFieldTicks,List.length_append,measureTicks_length,List.length_cons,List.length_nil,
    CircuitRegionBounds.fieldWidth]
  omega

private def amplificationTicks (columns width : List Unit) : List Unit :=
  ((columns ++ width).flatMap fun _ => columns) ++ width ++ columns ++ columns ++ [(),()]

private theorem replicateFields_length (xs ys : List Unit) :
    (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

private theorem amplificationTicks_length (columns width : List Unit) :
    (amplificationTicks columns width).length = amplificationExponent columns.length width.length := by
  simp only [amplificationTicks, List.length_append,replicateFields_length,List.length_cons,List.length_nil,
    amplificationExponent]
  omega

def denseRecoveryWithTicks (input : List DenseConstraint × List Rational × List Unit) : IntegerRecoveryInput :=
  let (rows,point,field) := input
  let scaled := clearRows rows
  let columns := point.map fun _ => ()
  let width := field.flatMap fun _ => () :: () :: columns
  let factor := powerFor (2,amplificationTicks columns width)
  let denominator := 2*powerFor (factor,() :: scaled.map fun _ => ())
  ⟨scaled,point,factor,denominator⟩

theorem denseRecoveryWithTicks_eq (rows : List DenseConstraint) (point : List Rational) (field : List Unit) :
    denseRecoveryWithTicks (rows,point,field) = denseRecoveryInput rows point field.length := by
  simp only [denseRecoveryWithTicks,denseRecoveryInput,powerFor_eq,amplificationTicks_length,
    replicateFields_length,List.length_cons,List.length_map]

ptime_compile circuitFieldTicks
ptime_compile denseRecoveryWithTicks

end TFNP.LinearSystem
