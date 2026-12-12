import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AssemblyEquations
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SectorMesa

/-! # The final sector maximum and complementary output -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

private def parityAt (j : Nat) : Parity := sectorParities[j]?.getD (false,false)

private theorem parityAt_index (p : Parity) : parityAt (parityIndex p).val = p := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> rfl

private theorem parityIndex_at (j : Fin 4) : (parityIndex (parityAt j.val)).val = j.val := by
  have check : ∀ k : Fin 4, (parityIndex (parityAt k.val)).val = k.val := by decide
  exact check j

private theorem assembly_outputs (x : EndOfPotentialLine.Instance) :
    (assemblySchedule x).1.map (fun s => s.block.output) =
      (List.range 4).map (fun j => (assemblySector x (parityAt j)).block.output) := by
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range,assemblySchedule_length]
  · intro j a b
    have valid : j < 4 := by simpa only [List.length_map,List.length_range] using b
    have idx : (parityIndex (parityAt j)).val = j := parityIndex_at ⟨j,valid⟩
    simp only [List.getElem_map,List.getElem_range,assemblySector,idx]

private theorem top_output_range (x : EndOfPotentialLine.Instance) (v offset : Nat → Rat) (noise : Rat)
    (small : noise ≤ 1/1024) (bounded : ∀ j, |offset j| ≤ noise)
    (sectors : ∀ p : Parity,
      4 < (assemblySector x p).start ∧
      (assemblySector x p).block = canonicalParityBlock x p (assemblySector x p).start ∧
      GateEquations v offset (assemblySector x p).start (assemblySector x p).block.gates) :
    ∀ r ∈ (assemblySchedule x).1.map (fun s => s.block.output),
      1/4-23*noise ≤ v r ∧ v r ≤ 3/4+23*noise := by
  intro r member
  rw [assembly_outputs] at member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨large,eq,laws⟩ := sectors (parityAt j)
  rw [eq] at laws ⊢
  exact parityBlock_output_range (canonicalOracle x (parityAt j)) (assemblySector x (parityAt j)).start
    v offset noise large (canonicalOracle_positive x (parityAt j)) small bounded laws

theorem assembly_top (x : EndOfPotentialLine.Instance) (v offset : Nat → Rat) (noise : Rat)
    (inside : InBox (fun j => v j.val)) (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset 2 (assembleMesaCircuit (canonicalSectors x))) :
    v ((assembleMesaCircuit (canonicalSectors x)).length+1) =
      clip (1-sectorMaximum (fun p =>
        sectorValue (canonicalOracle x p) (assemblySector x p).start v (assemblySectorShift x offset p))) := by
  let plan := assemblySchedule x
  let pick := assemblyMaximum x
  let outputs := plan.1.map (fun s => s.block.output)
  let e := comparisonLeafOffsets true offset plan.2 3
  let input := fun j => (assemblySector x (parityAt j)).block.output
  let leaf := fun j => v (input j)+e[j]?.getD 0
  let norm := fun z : Rat => 2*z-1/2-offset pick.next
  let sectors := fun p => sectorValue (canonicalOracle x p) (assemblySector x p).start v (assemblySectorShift x offset p)
  obtain ⟨_,laws,comparison,last⟩ := assembly_gateEquations x v offset noise inside bounded small steps
  have len : outputs.length = 4 := by rw [show outputs.length = plan.1.length from List.length_map _]; exact assemblySchedule_length x
  have range := top_output_range x v offset noise small bounded laws
  have selected := compareBlock_leaf_extremum true v offset plan.2 outputs (fun eq => by simp [eq] at len)
    (1/4-23*noise) (3/4+23*noise) noise range
    (by rw [len]; norm_num; linarith only [small]) (by rw [len]; norm_num; linarith only [small])
    bounded (by linarith only [small]) comparison
  dsimp only at selected
  simp only [↓reduceIte,len] at selected
  change (List.zipWith (fun j d => v j+d) outputs e).max? = some (v pick.output) at selected
  rw [show outputs = _ from assembly_outputs x,zipWith_range_map 4 input (fun j d => v j+d) e 0
    (comparisonLeafOffsets_length ..)] at selected
  change ((List.range 4).map leaf).max? = some (v pick.output) at selected
  obtain ⟨hit,dom⟩ := List.max?_eq_some_iff.mp selected
  have normalize (p : Parity) : sectors p = norm (leaf (parityIndex p).val) := by
    obtain ⟨_,eq,_⟩ := laws p
    dsimp only [sectors,sectorValue,norm,leaf,input]
    rw [parityAt_index,eq]
    unfold assemblySectorShift
    change 2*v (parityBlock (canonicalOracle x p) (mesaOracleCircuit (canonicalOracle x p)) (assemblySector x p).start).output-
      1/2+(2*(e[(parityIndex p).val]?.getD 0)-offset pick.next) =
      2*(v (parityBlock (canonicalOracle x p) (mesaOracleCircuit (canonicalOracle x p)) (assemblySector x p).start).output+
        e[(parityIndex p).val]?.getD 0)-1/2-offset pick.next
    ring
  have mon : Monotone norm := by intro a b ab; dsimp only [norm]; linarith only [ab]
  have eq : sectorMaximum sectors = norm (v pick.output) := by
    apply le_antisymm
    · apply Finset.sup'_le _ _
      intro p _
      rw [normalize]
      exact mon (dom _ (List.mem_map.mpr ⟨(parityIndex p).val,List.mem_range.mpr (parityIndex p).isLt,rfl⟩))
    · obtain ⟨j,mem,eq⟩ := List.mem_map.mp hit
      have idx : (parityIndex (parityAt j)).val = j := parityIndex_at ⟨j,List.mem_range.mp mem⟩
      rw [← eq,← idx,← normalize]
      exact Finset.le_sup' _ (Finset.mem_univ (parityAt j))
  change _ = clip (1-sectorMaximum sectors)
  rw [last,eq]
  congr 1
  dsimp only [norm]
  ring

end TFNP.QuadraticKKT.StaircaseSmoothing
