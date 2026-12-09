import TFNP.Reductions.ContinuousLocalOptToEndOfLine.SampledCell
import TFNP.Reductions.ContinuousLocalOptToLocalOpt.MeshWitnessSize
import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyVertex

/-! # Read the four bounded rational points of a full-dimensional grid key -/

namespace TFNP.ContinuousLocalOpt

open Kuhn LinearFixpoint RationalCircuit

def displacementPointFromKey (input : Nat × GridKey × Nat) : RationalPoint :=
  let (mesh,key,k) := input
  let weights := keyVertexWeights (key.origin,key.order,k)
  ⟨gridRational mesh (weights[0]?.getD 0),gridRational mesh (weights[1]?.getD 0),gridRational mesh (weights[2]?.getD 0)⟩

theorem displacementPointFromKey_inCube (mesh : Nat) (positive : 0 < mesh) (key : GridKey) (k : Nat) :
    (displacementPointFromKey (mesh,key,k)).inCube = true := by
  unfold displacementPointFromKey RationalPoint.inCube
  simp only [gridRational_inUnit _ _ positive,Bool.and_self]

theorem displacementPointFromKey_correct {side : Int} (mesh : Nat) (cell : GridCell 3 side)
    (full : cell.dimension = 3) (k : Fin 4) :
    displacementPointFromKey (mesh,cell.key,k.val) =
      sampledCellPoint mesh (full ▸ cell.simplex) k := by
  rcases cell with ⟨n,bound,s,domain⟩
  change n = 3 at full
  subst n
  have row := (GridCell.mk 3 bound s domain).keyVertexWeights_correct k
  unfold displacementPointFromKey sampledCellPoint pointFromSamples kuhnPoint kuhnCoordinates gridCoordinates
  dsimp only
  rw [row]
  rfl

private theorem displacementSlotSize (x : Instance) : (displacementGridTicks x.data).length ≤ x.sizeMeasure+3 := by
  simp only [displacementGridTicks,List.length_append,List.length_cons,List.length_nil,magnitudeSize,
    Instance.sizeMeasure,Rational.encodedLength]
  omega

theorem displacementPointFromKey_size (x : Instance) (key : GridKey) (k : Nat) (r : Rational)
    (member : r ∈ (displacementPointFromKey (displacementMesh x.data,key,k)).coordinates) :
    r.encodedLength ≤ 32*x.sizeMeasure := by
  let m := displacementMesh x.data
  have fit := displacementGridTicks_fits x.data
  have positive := displacementMesh_pos x.data
  have upper := displacementSlotSize x
  have n := one_le_measure x
  have entries (i : Nat) : (gridRational m i).encodedLength ≤ 32*x.sizeMeasure := by
    have small : m ≤ 2^(displacementGridTicks x.data).length := by unfold m; omega
    have size := gridRational_encodedLength m i _ positive small
    omega
  change r ∈ [gridRational m _,gridRational m _,gridRational m _] at member
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
  rcases member with rfl | rfl | rfl <;> exact entries _

ptime_compile displacementPointFromKey

end TFNP.ContinuousLocalOpt
