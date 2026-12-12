import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SectorAssemblyLayout

/-! # Local equations of the assembled sector circuit -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

theorem assemblyRails_values (v offset : Nat → Rat) (noise : Rat)
    (inside : InBox (fun j => v j.val)) (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset 2 assemblyRails) :
    v 4 = 1/2+offset 4 ∧ v 2 = 1/4+v 0/4+offset 2 ∧ v 3 = 1/4+v 1/4+offset 3 := by
  have xBox : 0 ≤ v 0 ∧ v 0 ≤ 1 := inside 0
  have yBox : 0 ≤ v 1 ∧ v 1 ≤ 1 := inside 1
  have x := steps.head
  have y := steps.tail.head
  have fixed := steps.tail.tail.head
  have quarter : (⟨1,4⟩ : Rational).toRat = 1/4 := by norm_num [Rational.toRat_eq_div]
  have half : (⟨1,2⟩ : Rational).toRat = 1/2 := by norm_num [Rational.toRat_eq_div]
  simp only [scaleGate_value,constantGate_value,quarter,half] at x y fixed
  have clamp (z : Rat) (range : 1/4-noise ≤ z ∧ z ≤ 1/2+noise) : clip z = z := by
    rw [clip,min_eq_right (by linarith only [range.2,small]),max_eq_right (by linarith only [range.1,small])]
  rw [clamp _ (by constructor <;> linarith only [(abs_le.mp (bounded 2)).1,(abs_le.mp (bounded 2)).2,
    xBox.1,xBox.2])] at x
  rw [clamp _ (by constructor <;> linarith only [(abs_le.mp (bounded 3)).1,(abs_le.mp (bounded 3)).2,
    yBox.1,yBox.2])] at y
  rw [clamp _ (by constructor <;> linarith only [(abs_le.mp (bounded 4)).1,(abs_le.mp (bounded 4)).2])] at fixed
  exact ⟨fixed,by linarith only [x],by linarith only [y]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem assembly_gateEquations (x : EndOfPotentialLine.Instance) (v offset : Nat → Rat) (noise : Rat)
    (inside : InBox (fun j => v j.val)) (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset 2 (assembleMesaCircuit (canonicalSectors x))) :
    let plan := assemblySchedule x
    let pick := assemblyMaximum x
    (v 4 = 1/2+offset 4 ∧ v 2 = 1/4+v 0/4+offset 2 ∧ v 3 = 1/4+v 1/4+offset 3) ∧
      (∀ p : Parity,
        4 < (assemblySector x p).start ∧
        (assemblySector x p).block = canonicalParityBlock x p (assemblySector x p).start ∧
        GateEquations v offset (assemblySector x p).start (assemblySector x p).block.gates) ∧
      GateEquations v offset plan.2 pick.gates ∧
      v ((assembleMesaCircuit (canonicalSectors x)).length+1) =
        clip (3/2-2*v pick.output+offset pick.next) := by
  let plan := assemblySchedule x
  let pick := assemblyMaximum x
  let bank := plan.1.flatMap (fun b => b.block.gates)
  let finish := scaleGate pick.output ⟨-2,1⟩ ⟨3,2⟩
  let outputs := plan.1.map (fun b => b.block.output)
  have shape : assembleMesaCircuit (canonicalSectors x) =
      assemblyRails++bank++pick.gates++[finish] := canonicalAssembly_parts x
  rw [shape,List.append_assoc,List.append_assoc] at steps
  obtain ⟨railSteps,rest⟩ := steps.split
  change GateEquations v offset 5 (bank++(pick.gates++[finish])) at rest
  obtain ⟨bankSteps,tail⟩ := rest.split
  have blockReady (p : Parity) (_ : p ∈ sectorParities) (base : Nat) (later : 5 ≤ base) :
      BlockReady base (canonicalParityBlock x p base) :=
    canonicalParityBlock_ready x p base (by omega)
  have bankEnd : plan.2 = 5+bank.length := scheduleBlocks_next (canonicalParityBlock x) sectorParities 5 blockReady
  rw [← bankEnd] at tail
  obtain ⟨maxSteps,complement⟩ := tail.split
  have maxLayout : pick.next = plan.2+pick.gates.length := by
    change (compareBlock true plan.2 (outputs.headD 0) (outputs.drop 1)).next =
      plan.2+(compareBlock true plan.2 (outputs.headD 0) (outputs.drop 1)).gates.length
    rw [compareBlock_next,compareBlock_length]
  rw [← maxLayout] at complement
  have choice := scheduleBlocks_entry (canonicalParityBlock x) sectorParities 5 blockReady
  have localLaw := scheduleBlocks_equations (canonicalParityBlock x) sectorParities 5 v offset blockReady bankSteps
  refine ⟨assemblyRails_values v offset noise inside bounded small railSteps,?_,maxSteps,?_⟩
  · intro p
    let part := assemblySector x p
    have member : part ∈ plan.1 := List.getElem_mem _
    obtain ⟨earlier,shape',_⟩ := choice part member
    have eq : part.item = p := assemblySector_item x p
    rw [eq] at shape'
    exact ⟨(by decide : 4 < 5).trans_le earlier,shape',localLaw part member⟩
  · have index : (assembleMesaCircuit (canonicalSectors x)).length+1 = pick.next := by
      rw [shape]
      simp only [List.length_append,List.length_cons,List.length_nil]
      have railsLen : assemblyRails.length = 3 := rfl
      omega
    have value := complement.head
    rw [index,value,scaleGate_value]
    norm_num [Rational.toRat_eq_div,sub_eq_add_neg]
    congr 1
    ring

end TFNP.QuadraticKKT.StaircaseSmoothing
