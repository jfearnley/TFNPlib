import TFNP.Problems.ContinuousLocalOpt.Totality
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.ApproxMesh
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.DisplacementSampling
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnColorFamily
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSampling

/-! # Recover continuous witnesses from displacement colors in a Kuhn cell -/

namespace TFNP.ContinuousLocalOpt

open LinearFixpoint RationalCircuit

def displacementSide (d : InstanceData) : Int := 3 * (displacementMesh d : Int)

theorem displacementSide_pos (d : InstanceData) : 0 < displacementSide d := by
  have h : (0 : Int) < displacementMesh d := by exact_mod_cast displacementMesh_pos d
  unfold displacementSide
  omega

def displacementFamily (d : InstanceData) : Kuhn.ColorFamily 3 (displacementSide d) :=
  Kuhn.ColorFamily.fromColor 3 (displacementSide d) (displacementSide_pos d).le
    (gridColor d.update (displacementMesh d))
    (gridColor_isSperner (by decide) d.update (displacementMesh d) (displacementMesh_pos d))

theorem displacementFamily_top (d : InstanceData) :
    (displacementFamily d).color 3 (le_refl _) = gridColor d.update (displacementMesh d) :=
  Kuhn.ColorFamily.fromColor_top ..

def pointFromSamples (values : List Rational) : RationalPoint :=
  ⟨read values 0,read values 1,read values 2⟩

theorem pointFromSamples_coordinates (values : List Rational) (width : values.length = 3) :
    (pointFromSamples values).coordinates = values := by
  match values with
  | [a,b,c] => rfl
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at width

theorem pointFromSamples_component (values : List Rational) (i : Fin 3) :
    (pointFromSamples values).toPoint i = (read values i.val).toRat := by
  fin_cases i <;> rfl

def sampledCellPoint (mesh : Nat) (s : Kuhn.Simplex 3) (k : Fin 4) : RationalPoint :=
  pointFromSamples (kuhnPoint mesh s k)

theorem sampledCellPoint_update (d : InstanceData) (mesh : Nat) (s : Kuhn.Simplex 3) (k : Fin 4) (i : Fin 3) :
    (updateValue d (sampledCellPoint mesh s k)).toPoint i = kuhnImage d.update mesh s k i := by
  have inputs : (sampledCellPoint mesh s k).coordinates = kuhnPoint mesh s k :=
    pointFromSamples_coordinates _ (by simp [kuhnPoint])
  change (d.updateAt (d.update.evaluate (sampledCellPoint mesh s k).coordinates)).toPoint i = _
  rw [inputs]
  fin_cases i <;> rfl

theorem sampledCellPoint_inCube (mesh : Nat) (positive : 0 < mesh) (s : Kuhn.Simplex 3) (k : Fin 4) :
    (sampledCellPoint mesh s k).inCube = true := by
  have input (i : Fin 3) : inUnit (read (kuhnPoint mesh s k) i.val) = true := by
    have atIndex : i.val < (kuhnPoint mesh s k).length := by simp [kuhnPoint]
    have valid : (read (kuhnPoint mesh s k) i.val).valid = true := by
      unfold RationalCircuit.read
      rw [List.getElem?_eq_getElem atIndex,Option.getD_some]
      exact List.all_eq_true.mp (samplePoint_valid ..) _ (List.getElem_mem atIndex)
    apply (inUnit_iff _).mpr
    refine ⟨valid,?_⟩
    change 0 ≤ (read (samplePoint mesh _) i.val).toRat ∧ (read (samplePoint mesh _) i.val).toRat ≤ 1
    rw [samplePoint_read _ _ _ (by simpa only [kuhnCoordinates_length] using i.isLt),kuhnCoordinates_at]
    have den : (0 : Rat) < mesh := by exact_mod_cast positive
    exact ⟨div_nonneg (by positivity) den.le,
      (div_le_iff₀ den).mpr (by rw [one_mul]; exact_mod_cast min_le_left mesh _)⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨input 0,input 1⟩,input 2⟩

/-- A fully colored cell gives a local optimum or a potential Lipschitz
violation, provided its tested update pairs satisfy the Lipschitz claim. -/
theorem sampledCell_witness (d : InstanceData) (valid : d.valid = true) (s : Kuhn.Simplex 3)
    (domain : s.InChamber (displacementSide d))
    (fully : Function.Surjective (kuhnColor d.update (displacementMesh d) s)) (k : Fin 4)
    (holds : ∀ j : Fin 4,
      squaredDistance (updateValue d (sampledCellPoint (displacementMesh d) s k)).toPoint
        (updateValue d (sampledCellPoint (displacementMesh d) s j)).toPoint ≤ d.lipschitz.toRat^2 *
          squaredDistance (sampledCellPoint (displacementMesh d) s k).toPoint
            (sampledCellPoint (displacementMesh d) s j).toPoint) :
    let p := sampledCellPoint (displacementMesh d) s k
    let q := updateValue d p
    (potentialValue d p).toRat - d.epsilon.toRat ≤ (potentialValue d q).toRat ∨
      d.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
        ((potentialValue d p).toRat - (potentialValue d q).toRat)^2 := by
  let mesh := displacementMesh d
  let p := sampledCellPoint mesh s k
  let q := updateValue d p
  let sample := sampledCellPoint mesh s
  let L := d.lipschitz.toRat
  let delta := (1 : Rat)/mesh
  simp only [InstanceData.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨⟨⟨_,epsValid⟩,epsNumerator⟩,lipValid⟩,lipNumerator⟩ := valid
  have eps : 0 < d.epsilon.toRat := by
    rw [← Rat.num_pos,(Rational.fields_of_valid _ epsValid).1]
    exact epsNumerator
  have lip : 0 ≤ L := by
    unfold L
    rw [← Rat.num_nonneg,(Rational.fields_of_valid _ lipValid).1]
    exact lipNumerator
  have positive := displacementMesh_pos d
  have step : 0 ≤ delta := by unfold delta; positivity
  have near (j : Fin 4) (i : Fin 3) : |p.toPoint i - (sample j).toPoint i| ≤ delta := by
    rw [show p.toPoint i = (read (kuhnPoint mesh s k) i.val).toRat from pointFromSamples_component _ _,
      show (sample j).toPoint i = (read (kuhnPoint mesh s j) i.val).toRat from pointFromSamples_component _ _]
    exact one_mesh_distance domain mesh positive k j i
  have distance (j : Fin 4) : squaredDistance p.toPoint (sample j).toPoint ≤ 3*delta^2 := by
    have square (i : Fin 3) : (p.toPoint i - (sample j).toPoint i)^2 ≤ delta^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (near j i) 2
    unfold squaredDistance
    linarith [square 0,square 1,square 2]
  classical
  obtain ⟨lo,lowColor⟩ := fully 0
  choose hi highColor using fun i : Fin 3 => fully i.rev.succ
  have low (i : Fin 3) : (sample lo).toPoint i ≤ (updateValue d (sample lo)).toPoint i := by
    rw [show (sample lo).toPoint i = (read (kuhnPoint mesh s lo) i.val).toRat from pointFromSamples_component _ _,
      sampledCellPoint_update]
    exact (clamped_weight_signs domain d.update mesh positive lo i).1 lowColor
  have high (i : Fin 3) : (updateValue d (sample (hi i))).toPoint i ≤ (sample (hi i)).toPoint i+delta := by
    rw [show (sample (hi i)).toPoint i = (read (kuhnPoint mesh s (hi i)) i.val).toRat from pointFromSamples_component _ _,
      sampledCellPoint_update]
    exact (clamped_weight_signs domain d.update mesh positive (hi i) i).2 (highColor i)
  have residual := displacedCell_distance L delta lip step p.toPoint q.toPoint
    (fun _ => (sample lo).toPoint) (fun i => (sample (hi i)).toPoint)
    (fun u => (updateValue d (fromPoint u)).toPoint)
    (fun i => near lo i) (fun i => near (hi i) i) (fun _ => distance lo) (fun i => distance (hi i))
  have cube (j : Fin 4) := sampledCellPoint_inCube mesh positive s j
  have roundtrip (j : Fin 4) : fromPoint (sample j).toPoint = sample j := fromPoint_roundtrip _ (cube j)
  have pointEq : fromPoint p.toPoint = p := roundtrip k
  have small := residual
    (fun _ => by rw [pointEq,roundtrip]; exact holds lo)
    (fun i => by rw [pointEq,roundtrip]; exact holds (hi i))
    (fun i => by rw [roundtrip]; exact low i)
    (fun i => by rw [roundtrip]; exact high i)
    (by rw [pointEq])
  have outputEq : fromPoint q.toPoint = q := fromPoint_roundtrip _ (updateCube d p)
  have result := displacedCell_witness d.epsilon.toRat L delta eps lip step
    (displacementMesh_bound d epsValid epsNumerator lipValid lipNumerator)
    (fun u => (potentialValue d (fromPoint u)).toRat) p.toPoint q.toPoint small
  rw [pointEq,outputEq] at result
  exact result

end TFNP.ContinuousLocalOpt
