import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaCircuitBlocks

/-!
# Assemble the perturbed mesa circuit

Each parity branch evaluates five shifted probes. The median is the
maximum over the minima of the ten triples. The circuit ends with
the complement of the maximum over the four parity branches.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanCircuit LinearFixpoint StaircaseSmoothing

def probeBlock (o : MesaOracle) (c : NandNetlist) (probe base : Nat) : ClippedBlock :=
  let count := powerFor (2,o.addressWidth)
  let x := probeAddressGates 0 base count o.xOdd probe o.addressWidth
  let yBase := base+x.length
  let y := probeAddressGates 1 yBase count o.yOdd probe o.addressWidth
  let inputs := probeAddressWires o.addressWidth base ++ probeAddressWires o.addressWidth yBase
  let start := yBase+y.length
  let boolean := c.gates.map (embedNandGate inputs start)
  let planes := evaluateMesaBlock o (start+boolean.length) (4,2,3)
    (c.outputs.map (nandWireAddress inputs start))
  ⟨x ++ y ++ boolean ++ planes.gates,planes.next,planes.output⟩

def triples : List (Nat × Nat × Nat) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,2,3),(0,2,4),(0,3,4),(1,2,3),(1,2,4),(1,3,4),(2,3,4)]

def probeMedianBlock (base : Nat) (probeOutputs : List Nat) : ClippedBlock :=
  let branch := triples.foldl (fun state t =>
    let a := probeOutputs[t.1]?.getD 0
    let b := probeOutputs[t.2.1]?.getD 0
    let c := probeOutputs[t.2.2]?.getD 0
    let part := minBlock state.2.1 a [b,c]
    (state.1 ++ part.gates,part.next,state.2.2 ++ [part.output])) ([],base,[])
  let choose := maxBlock branch.2.1 (branch.2.2.headD 0) (branch.2.2.drop 1)
  ⟨branch.1 ++ choose.gates,choose.next,choose.output⟩

def parityBlock (o : MesaOracle) (c : BooleanCircuit) (base : Nat) : ClippedBlock :=
  let net := c.assembleNandNetlist
  let probes := (List.range 5).foldl (fun state probe =>
    let part := probeBlock o net probe state.2.1
    (state.1 ++ part.gates,part.next,state.2.2 ++ [part.output])) ([],base,[])
  let choose := probeMedianBlock probes.2.1 probes.2.2
  ⟨probes.1 ++ choose.gates,choose.next,choose.output⟩

abbrev AssemblyState := List AffineGate × Nat × List Nat

def initialAssembly : AssemblyState :=
  ([scaleGate 0 ⟨1,4⟩ ⟨1,4⟩,scaleGate 1 ⟨1,4⟩ ⟨1,4⟩,constantGate ⟨1,2⟩],5,[])

def appendSector (input : AssemblyState × ClippedBlock) : AssemblyState :=
  (input.1.1 ++ input.2.gates,input.2.next,input.1.2.2 ++ [input.2.output])

def placeSector (state : AssemblyState) (sector : MesaOracle × BooleanCircuit) : AssemblyState :=
  appendSector (state,parityBlock sector.1 sector.2 state.2.1)

def finishAssembly (state : AssemblyState) : List AffineGate :=
  let highest := maxBlock state.2.1 (state.2.2.headD 0) (state.2.2.drop 1)
  state.1 ++ highest.gates ++ [scaleGate highest.output ⟨-2,1⟩ ⟨3,2⟩]

def assembleMesaCircuit (sectors : List (MesaOracle × BooleanCircuit)) : List AffineGate :=
  finishAssembly (sectors.foldl placeSector initialAssembly)

end TFNP.QuadraticKKT.Backpropagation
