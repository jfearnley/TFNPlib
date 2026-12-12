import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleCircuit
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleProbeAddresses

/-! # Oracle circuit outputs at the parity address of a probe -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa MeteredSubdivision

theorem mesaOracleCircuit_lookupReady (o : MesaOracle) :
    (mesaOracleCircuit o).valid = true ∧
      (mesaOracleCircuit o).inputWidth = o.axes.length ∧ (mesaOracleCircuit o).outputWidth = o.outputs.length := by
  let w := List.replicate o.axes.length false
  obtain ⟨valid,inputs,outputs,_⟩ := mesaOracleCircuit_correct o w (List.length_replicate ..)
  exact ⟨valid,inputs,outputs⟩

theorem mesaOracleCircuit_probeLookup (o : MesaOracle) (p : Point) (inside : InBox p) (j : Probe) :
    let width := o.addressWidth.length
    let input := gridAddress width (o.bucket p j 0) ++ gridAddress width (o.bucket p j 1)
    let i := o.probeCenter p inside j
    let planes := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    (mesaOracleCircuit o).eval input =
      GridCoordinates.encode o.coefficientWidth (planes.map fun a => (a+(o.centerOffset : Int)).toNat) := by
  let a := o.bucket p j 0
  let b := o.bucket p j 1
  let w := gridAddress o.addressWidth.length a ++ gridAddress o.addressWidth.length b
  let i := o.probeCenter p inside j
  have width : w.length = o.axes.length := by
    simp only [w,MesaOracle.axes,List.length_append,gridAddress_length]
  have law := (mesaOracleCircuit_correct o w width).2.2.2
  have address : o.gridAddress w = ((i 0).val,(i 1).val) :=
    mesaOracle_gridAddress o a b (mesaOracle_bucket_fits o p inside j 0) (mesaOracle_bucket_fits o p inside j 1)
  change (mesaOracleCircuit o).eval w = _
  rw [law,evaluateMesaOracle,MesaOracle.numerators,address]
  rfl

end TFNP.QuadraticKKT.StaircaseSmoothing
