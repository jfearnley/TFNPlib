import TFNP.Core.Composition
import TFNP.Reductions.EndOfLineToStrongSperner.FoldedLabelProgram

/-! # Decode the two axes with the shared, certified fold schedule -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

abbrev FoldedPointInput := EndOfLine.Instance × List Nat
abbrev PointPlan := (Nat × List FoldStep) × List Nat
abbrev AxisDecodeInput := List FoldStep × (Nat × List Nat)
abbrev AxisDecodeOutput := Nat × List Nat

def refinementWidth (input : FoldedPointInput) : Nat := refinementSide input.1
def pointCoordinates (input : FoldedPointInput) : List Nat := input.2

def pointOfPlan (input : PointPlan) (vertical : Bool) : AxisDecodeInput :=
  let ((last,steps),point) := input
  let (yAux,rest) := point.splitAt steps.length
  let (xAux,xy) := rest.splitAt steps.length
  (steps,if vertical then (min last (xy[1]?.getD 0),yAux)
    else (min last (xy[0]?.getD 0),xAux))

def horizontalPlan (input : PointPlan) : AxisDecodeInput := pointOfPlan input false
def verticalPlan (input : PointPlan) : AxisDecodeInput := pointOfPlan input true
def pointFromAxes (input : AxisDecodeOutput × AxisDecodeOutput) : GridPoint := ⟨input.1.1,input.2.1⟩

ptime_encoding foldedCoordinateInputEncoding : FoldedPointInput
ptime_encoding foldCoordinatesEncoding : List Nat
ptime_encoding foldScheduleEncoding : Nat × List FoldStep
ptime_encoding pointPlanEncoding : PointPlan
ptime_encoding axisDecodeInputEncoding : AxisDecodeInput
ptime_encoding axisDecodeOutputEncoding : AxisDecodeOutput
ptime_encoding axesDecodeEncoding : AxisDecodeOutput × AxisDecodeOutput

ptime_compile refinementWidth
ptime_compile pointCoordinates
ptime_compile horizontalPlan
ptime_compile verticalPlan
ptime_compile pointFromAxes

noncomputable def restorePlanarPointCertificate :
    @Certificate FoldedPointInput (fun _ => GridPoint) foldedCoordinateInputEncoding
      (fun _ => GridPoint.binaryEncoding) restorePlanarPoint := by
  let state := PairInput.ofCanonical pointPlanEncoding (a := foldScheduleEncoding) (b := foldCoordinatesEncoding) (by
    intro schedule coords
    change constructor 0 (foldScheduleEncoding.encode schedule ++ (foldCoordinatesEncoding.encode coords ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let axes := PairInput.ofCanonical axesDecodeEncoding (a := axisDecodeOutputEncoding) (b := axisDecodeOutputEncoding) (by
    intro u v
    change constructor 0 (axisDecodeOutputEncoding.encode u ++ (axisDecodeOutputEncoding.encode v ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let schedule := axisFoldSchedule_tm_certificate.comp refinementWidth_tm_certificate
  let planned := (state.adapt (Certificate.identity pointPlanEncoding)).comp
    (PairCertificate.pair schedule pointCoordinates_tm_certificate)
  let point := (axes.adapt pointFromAxes_tm_certificate).comp (PairCertificate.pair
    (restoreAxis_tm_certificate.comp horizontalPlan_tm_certificate) (restoreAxis_tm_certificate.comp verticalPlan_tm_certificate))
  exact point.comp planned

end TFNP.PlanarPath
