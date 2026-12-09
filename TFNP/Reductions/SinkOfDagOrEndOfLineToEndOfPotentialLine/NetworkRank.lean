import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkWireFormat

/-! # The encoded network has room for every output potential -/

namespace TFNP.PathCompression

open MeteredSubdivision

theorem networkWireAxes_length (x : Source) : (networkWireAxes x).length = 5*(networkTicks x).length := by
  simp [networkWireAxes,networkSlots]
  omega

theorem networkPotential_fits (x : Source) (ready : Ready x) (v : FiniteNode x) :
    (finiteGraph x ready).potential v < 2^(networkWireAxes x).length := by
  let width := (networkTicks x).length
  let power := (2 : Nat)^width
  let stage := dagLength (lineHoles x.2) (dagVertexCount x.1)
  let cap := indexedDagCap x.1
  let limit := cap*(stage+1)+stage
  let dag := indexedDag x.1 ready.dagValid
  have rankBound (p : DagPoint (dagVertexCount x.1)) :
      dagPotential (holes := lineHoles x.2) dag p ≤ limit :=
    dagPotential_bound dag cap (indexedDag_bounded x.1 ready.dagValid) p
  have taller : stage < power := by
    have row := stageRowBound x
    change lineHoles x.2+stage < power at row
    omega
  have wPos : 3 ≤ width := by simp [width,networkTicks]
  have capFits : cap ≤ power := by
    apply Nat.pow_le_pow_right (by decide)
    simp [width,networkTicks,BooleanCircuit.outputWidth]
    omega
  have wide : 8 ≤ power := Nat.pow_le_pow_right (show 0 < (2 : Nat) by decide) wPos
  have limitFits : limit ≤ power^2+power := by
    have scaled := Nat.mul_le_mul capFits (Nat.succ_le_of_lt taller)
    change cap*(stage+1) ≤ power*power at scaled
    simpa only [limit,pow_two] using Nat.add_le_add scaled taller.le
  have factor : 2*limit+2 < power^3 := by
    have good : (8 : Int) ≤ power := by exact_mod_cast wide
    have nonneg : 0 ≤ (power : Int)^2*((power : Int)-3) :=
      mul_nonneg (sq_nonneg _) (by omega)
    have boundInt : (limit : Int) ≤ (power : Int)^2+power := by exact_mod_cast limitFits
    have higher : (2 : Int)*limit+2 < (power : Int)^3 := by
      have square : (0 : Int) < (power : Int)^2-2*power-2 := by nlinarith [sq_nonneg ((power : Int)-2)]
      nlinarith only [nonneg,boundInt,square]
    exact_mod_cast higher
  have advertised : power^3 ≤ 2^(networkWireAxes x).length := by
    unfold power
    rw [← pow_mul,networkWireAxes_length]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply lt_of_le_of_lt _ (factor.trans_le advertised)
  change MirroredPaths.rank limit (dagPotential (holes := lineHoles x.2) dag) v.val ≤ 2*limit+2
  rcases v with ⟨v,_⟩
  cases v with
  | start => simp [MirroredPaths.rank]
  | forward _ p =>
    have fits := rankBound p
    change limit+2+dagPotential (holes := lineHoles x.2) dag p ≤ 2*limit+2
    omega
  | reverse _ p =>
    change limit+1-dagPotential (holes := lineHoles x.2) dag p ≤ 2*limit+2
    omega

end TFNP.PathCompression
