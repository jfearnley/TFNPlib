import TFNP.Core.Composition
import TFNP.Reductions.EndOfLineToStrongSperner.RefinedPathColor

/-! # Evaluate both refined signs from one set of four coarse colors -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

def samplePathWeights (input : EndOfLine.Instance × GridPoint) : ColorWeights :=
  let (x,p) := input
  let a := p.x/16
  let b := p.y/16
  interpolate 16 ((p.x : Int)-16*(a : Int)) ((p.y : Int)-16*(b : Int))
    (scaledPathColor (x,⟨a,b⟩)) (scaledPathColor (x,⟨a+1,b⟩))
    (scaledPathColor (x,⟨a,b+1⟩)) (scaledPathColor (x,⟨a+1,b+1⟩))

def refinedSignAt (last coordinate : Nat) (weight : Int) : Bool :=
  if coordinate == 0 then true
  else if coordinate == last then false
  else 0 ≤ weight

def refinedSignPair (input : EndOfLine.Instance × GridPoint) : Bits :=
  let (x,p) := input
  let last := refinementSide x
  let weight := samplePathWeights (x,p)
  [refinedSignAt last p.x weight.horizontal,refinedSignAt last p.y weight.vertical]

theorem refinedSignPair_eq (x : EndOfLine.Instance) (p : GridPoint) :
    refinedSignPair (x,p) = [refinedPathSign (x,p,false),refinedPathSign (x,p,true)] := rfl

structure CoarseColorState where
  source : EndOfLine.Instance
  point : GridPoint
  colors : List BrouwerColor
  deriving BinaryEncoding

def startColorState (input : EndOfLine.Instance × GridPoint) : CoarseColorState :=
  ⟨input.1,input.2,[]⟩

def nextColorQuery (state : CoarseColorState) : EndOfLine.Instance × GridPoint :=
  let a := state.point.x/16
  let b := state.point.y/16
  (state.source,match state.colors with
    | [] => ⟨a,b⟩
    | [_] => ⟨a+1,b⟩
    | [_,_] => ⟨a,b+1⟩
    | _ => ⟨a+1,b+1⟩)

def saveColor (input : CoarseColorState × BrouwerColor) : CoarseColorState :=
  ⟨input.1.source,input.1.point,input.2 :: input.1.colors⟩

def colorTick (state : CoarseColorState) : CoarseColorState :=
  saveColor (state,scaledPathColor (nextColorQuery state))

def finishColorState (state : CoarseColorState) : ColorWeights :=
  let p := state.point
  interpolate 16 ((p.x : Int)-16*(p.x/16 : Nat)) ((p.y : Int)-16*(p.y/16 : Nat))
    (state.colors[3]?.getD .negative) (state.colors[2]?.getD .negative)
    (state.colors[1]?.getD .negative) (state.colors[0]?.getD .negative)

def finishRefinedSigns (input : (EndOfLine.Instance × GridPoint) × ColorWeights) : Bits :=
  let ((x,p),weight) := input
  let last := refinementSide x
  [refinedSignAt last p.x weight.horizontal,refinedSignAt last p.y weight.vertical]

ptime_encoding coarsePointEncoding : EndOfLine.Instance × GridPoint
ptime_encoding coarseColorFrameEncoding : CoarseColorState × BrouwerColor
ptime_encoding refinedSignInputEncoding : (EndOfLine.Instance × GridPoint) × ColorWeights
ptime_encoding refinedSignOutputEncoding : Bits

ptime_compile startColorState
ptime_compile nextColorQuery
ptime_compile saveColor
ptime_compile finishColorState
ptime_compile finishRefinedSigns

noncomputable def colorTickCertificate :
    @Certificate CoarseColorState (fun _ => CoarseColorState) CoarseColorState.binaryEncoding
      (fun _ => CoarseColorState.binaryEncoding) colorTick := by
  let frame := PairInput.ofCanonical coarseColorFrameEncoding (a := CoarseColorState.binaryEncoding)
    (b := BrouwerColor.binaryEncoding) (by
      intro state color
      change constructor 0 (CoarseColorState.binaryEncoding.encode state ++
        (BrouwerColor.binaryEncoding.encode color ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  exact (frame.adapt saveColor_tm_certificate).comp (PairCertificate.pair
    (Certificate.identity CoarseColorState.binaryEncoding) (scaledPathColor_tm_certificate.comp nextColorQuery_tm_certificate))

noncomputable def samplePathWeightsCertificate :
    @Certificate (EndOfLine.Instance × GridPoint) (fun _ => ColorWeights) coarsePointEncoding
      (fun _ => ColorWeights.binaryEncoding) samplePathWeights :=
  finishColorState_tm_certificate.comp (colorTickCertificate.comp (colorTickCertificate.comp
    (colorTickCertificate.comp (colorTickCertificate.comp startColorState_tm_certificate))))

set_option maxHeartbeats 1200000 in
noncomputable def refinedSignPairCertificate :
    @Certificate (EndOfLine.Instance × GridPoint) (fun _ => Bits) coarsePointEncoding
      (fun _ => refinedSignOutputEncoding) refinedSignPair := by
  let frame : PairInput coarsePointEncoding ColorWeights.binaryEncoding :=
    PairInput.ofCanonical refinedSignInputEncoding (by
      intro point weights
      change constructor 0 (coarsePointEncoding.encode point ++ (ColorWeights.binaryEncoding.encode weights ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let finish : @Certificate ((EndOfLine.Instance × GridPoint) × ColorWeights) (fun _ => Bits)
      (pairEncoding coarsePointEncoding ColorWeights.binaryEncoding) (fun _ => refinedSignOutputEncoding)
      finishRefinedSigns := frame.adapt finishRefinedSigns_tm_certificate
  let input : @Certificate (EndOfLine.Instance × GridPoint) (fun _ => (EndOfLine.Instance × GridPoint) × ColorWeights)
      coarsePointEncoding (fun _ => pairEncoding coarsePointEncoding ColorWeights.binaryEncoding)
      (fun point => (point,samplePathWeights point)) :=
    PairCertificate.pair (Certificate.identity coarsePointEncoding) samplePathWeightsCertificate
  exact retypeCertificate (finish.comp input) id refinedSignPair (fun _ => rfl) (fun _ => rfl)

end TFNP.PlanarPath
