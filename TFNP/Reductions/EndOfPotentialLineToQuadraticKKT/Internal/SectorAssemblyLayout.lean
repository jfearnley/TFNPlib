import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityCircuit

/-! # Layout of the four-sector assembly and its final maximum -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

def sectorParities : List Parity := [(false,false),(false,true),(true,false),(true,true)]

def parityIndex (p : Parity) : Fin 4 :=
  ⟨(if p.1 then 2 else 0)+(if p.2 then 1 else 0),by rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide⟩

theorem parityIndex_select (p : Parity) :
    sectorParities[(parityIndex p).val]'(by exact (parityIndex p).isLt) = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

def canonicalOracle (x : EndOfPotentialLine.Instance) (p : Parity) : MesaOracle :=
  ⟨x,mesaAddressWidth x,p.1,p.2⟩

theorem canonicalOracle_positive (x : EndOfPotentialLine.Instance) (p : Parity) :
    0 < (canonicalOracle x p).addressWidth.length := by
  change 0 < (mesaAddressWidth x).length
  rw [mesaAddressWidth_length]
  omega

noncomputable def canonicalSector (x : EndOfPotentialLine.Instance) (p : Parity) : MesaOracle × BooleanCircuit :=
  let o := canonicalOracle x p
  (o,mesaOracleCircuit o)

noncomputable def canonicalSectors (x : EndOfPotentialLine.Instance) : List (MesaOracle × BooleanCircuit) :=
  sectorParities.map (canonicalSector x)

noncomputable def canonicalParityBlock (x : EndOfPotentialLine.Instance) (p : Parity) (base : Nat) : ClippedBlock :=
  let sector := canonicalSector x p
  parityBlock sector.1 sector.2 base

theorem canonicalParityBlock_ready (x : EndOfPotentialLine.Instance) (p : Parity) (base : Nat) (large : 4 < base) :
    BlockReady base (canonicalParityBlock x p base) := by
  let o := canonicalOracle x p
  have ⟨valid,width,_⟩ := mesaOracleCircuit_lookupReady o
  have inputPos : 0 < (mesaOracleCircuit o).inputWidth := by
    rw [width,MesaOracle.axes,List.length_append]
    have h := canonicalOracle_positive x p
    change 0 < o.addressWidth.length at h
    omega
  exact parityBlock_ready o _ base large valid width inputPos

theorem canonicalSectors_ready (x : EndOfPotentialLine.Instance) :
    ∀ s ∈ canonicalSectors x, s.2.valid = true ∧ s.2.inputWidth = s.1.axes.length ∧ 0 < s.2.inputWidth := by
  intro s mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  let o := canonicalOracle x p
  have ⟨valid,width,_⟩ := mesaOracleCircuit_lookupReady o
  change (mesaOracleCircuit o).valid = true ∧ (mesaOracleCircuit o).inputWidth = o.axes.length ∧
    0 < (mesaOracleCircuit o).inputWidth
  refine ⟨valid,width,?_⟩
  rw [width,MesaOracle.axes,List.length_append]
  have h := canonicalOracle_positive x p
  change 0 < o.addressWidth.length at h
  omega

noncomputable def assemblySchedule (x : EndOfPotentialLine.Instance) : List (ScheduledBlock Parity) × Nat :=
  scheduleBlocks (canonicalParityBlock x) sectorParities 5

theorem assemblySchedule_length (x : EndOfPotentialLine.Instance) :
    (assemblySchedule x).1.length = 4 := by
  unfold assemblySchedule
  rw [scheduleBlocks_length]
  rfl

noncomputable def assemblySector (x : EndOfPotentialLine.Instance) (p : Parity) : ScheduledBlock Parity :=
  (assemblySchedule x).1[(parityIndex p).val]'(by rw [assemblySchedule_length]; exact (parityIndex p).isLt)

theorem assemblySector_item (x : EndOfPotentialLine.Instance) (p : Parity) :
    (assemblySector x p).item = p := by
  let j := (parityIndex p).val
  have items := scheduleBlocks_items (canonicalParityBlock x) sectorParities 5
  change (assemblySchedule x).1.map ScheduledBlock.item = _ at items
  have eq := congrArg (fun xs : List Parity => xs[j]?) items
  have lhs : j < (assemblySchedule x).1.length := by rw [assemblySchedule_length]; exact (parityIndex p).isLt
  have rhs : j < sectorParities.length := (parityIndex p).isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem lhs,List.getElem?_eq_getElem rhs,Option.map_some,
    Option.some.injEq] at eq
  exact eq.trans (parityIndex_select p)

noncomputable def assemblyMaximum (x : EndOfPotentialLine.Instance) : ClippedBlock :=
  let plan := assemblySchedule x
  let outputs := plan.1.map (fun s => s.block.output)
  maxBlock plan.2 (outputs.headD 0) (outputs.drop 1)

def assemblyRails : List AffineGate :=
  [scaleGate 0 ⟨1,4⟩ ⟨1,4⟩,scaleGate 1 ⟨1,4⟩ ⟨1,4⟩,constantGate ⟨1,2⟩]

attribute [local irreducible] parityBlock mesaOracleCircuit

set_option maxRecDepth 4096 in
theorem canonicalAssembly_parts (x : EndOfPotentialLine.Instance) :
    let plan := assemblySchedule x
    let pick := assemblyMaximum x
    assembleMesaCircuit (canonicalSectors x) =
      assemblyRails ++ (plan.1.flatMap (fun s => s.block.gates)) ++ pick.gates ++
        [scaleGate pick.output ⟨-2,1⟩ ⟨3,2⟩] := by
  let plan := assemblySchedule x
  let pick := assemblyMaximum x
  let output := plan.1.map (fun s => s.block.output)
  let gates := plan.1.flatMap (fun s => s.block.gates)
  let add := fun (state : List AffineGate × Nat × List Nat) (sector : MesaOracle × BooleanCircuit) =>
    let part := parityBlock sector.1 sector.2 state.2.1
    (state.1++part.gates,part.next,state.2.2++[part.output])
  have fold := scheduleBlocks_fold (canonicalParityBlock x) sectorParities (assemblyRails,5,[])
  have built : (canonicalSectors x).foldl add (assemblyRails,5,[]) = (assemblyRails++gates,plan.2,output) := by
    simp only [canonicalSectors,List.foldl_map]
    exact fold
  change (let body := (canonicalSectors x).foldl add (assemblyRails,5,[])
    let choose := maxBlock body.2.1 (body.2.2.headD 0) (body.2.2.drop 1)
    body.1++choose.gates++[scaleGate choose.output ⟨-2,1⟩ ⟨3,2⟩]) = _
  rw [built]
  dsimp only
  have same : maxBlock plan.2 (output.headD 0) (output.drop 1) = pick := rfl
  rw [same]

noncomputable def assemblySectorShift (x : EndOfPotentialLine.Instance) (offset : Nat → Rat) (p : Parity) : Rat :=
  let eps := comparisonLeafOffsets true offset (assemblySchedule x).2 3
  2*(eps[(parityIndex p).val]?.getD 0)-offset (assemblyMaximum x).next

theorem assemblySectorShift_bound (x : EndOfPotentialLine.Instance) (offset : Nat → Rat) (p : Parity) (noise : Rat)
    (bounded : ∀ j, |offset j| ≤ noise) :
    |assemblySectorShift x offset p| ≤ 16*noise := by
  let eps := comparisonLeafOffsets true offset (assemblySchedule x).2 3
  let j := (parityIndex p).val
  have fit : j < eps.length := by dsimp only [eps]; rw [comparisonLeafOffsets_length]; exact (parityIndex p).isLt
  have e := comparisonLeafOffsets_bound true offset (assemblySchedule x).2 3 noise bounded eps[j] (List.getElem_mem fit)
  have nonneg : 0 ≤ noise := (abs_nonneg _).trans (bounded (assemblyMaximum x).next)
  change |2*(eps[j]?.getD 0)-offset (assemblyMaximum x).next| ≤ _
  rw [List.getElem?_eq_getElem fit,Option.getD_some]
  have triangle := abs_add_le (2*eps[j]) (-offset (assemblyMaximum x).next)
  rw [← sub_eq_add_neg,abs_neg,abs_mul,abs_of_pos (by norm_num : (0 : Rat) < 2)] at triangle
  norm_num at e
  nlinarith only [e,triangle,bounded (assemblyMaximum x).next,nonneg]

end TFNP.QuadraticKKT.StaircaseSmoothing
