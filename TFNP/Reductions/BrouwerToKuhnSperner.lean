import TFNP.Reductions.BrouwerToKuhnSperner.LabelSynthesis
import TFNP.Reductions.BrouwerToKuhnSperner.RecoveryCorrect

/-!
# Brouwer reduces to succinct Kuhn-Sperner search

Displacement labels on the ordered simplex satisfy the Sperner boundary
conditions. A fully colored simplex locates a mesh point with small
residual or a pair of mesh points exceeding the supplied Lipschitz bound.

## References

Kuhn, [Simplicial approximation of fixed points](https://pmc.ncbi.nlm.nih.gov/articles/PMC225246/),
and Fearnley, Goldberg, Hollender and Savani, Appendix D of
[The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929v4).
-/

namespace TFNP.Brouwer

open Kuhn LinearFixpoint PTime.Encoding

private theorem mesh_pos (x : Instance) (valid : x.valid = true) : 0 < x.mesh := by
  simp only [Instance.valid,Bool.and_eq_true_iff,decide_eq_true_eq] at valid
  exact valid.1.1.1.2

private theorem side_pos (x : Instance) (valid : x.valid = true) (dimension : 0 < x.circuit.inputs.length) :
    0 < x.gridSide := Nat.mul_pos dimension (mesh_pos x valid)

private theorem gridColor_supported (x : Instance) (valid : x.valid = true) (dimension : 0 < x.circuit.inputs.length)
    (point : Fin x.circuit.inputs.length → Int) (onGrid : InOrderedSimplex x.gridSide point) :
    KuhnSperner.supports (KuhnSperner.pointWeights point,x.gridSide,(gridColor x.circuit x.mesh point).val) = true := by
  let n := x.circuit.inputs.length
  let weights := KuhnSperner.pointWeights point
  let label := gridColor x.circuit x.mesh point
  have width : weights.length = n := List.length_ofFn ..
  have sperm : IsSperner x.gridSide (gridColor (n := n) x.circuit x.mesh) := by
    unfold Instance.gridSide
    push_cast
    exact gridColor_isSperner dimension x.circuit x.mesh (mesh_pos x valid)
  change KuhnSperner.supports (weights,x.gridSide,label.val) = true
  by_cases zero : label.val = 0
  · have slack := sperm.slack point onGrid (Fin.ext zero)
    rw [← KuhnSperner.pointWeights_sum _ _ onGrid] at slack
    have enough : weights.sum < x.gridSide := by exact_mod_cast slack
    simp [KuhnSperner.supports,zero,enough]
  · have bounded := label.isLt
    let i : Fin n := ⟨n-label.val,by omega⟩
    have coordinate : label = i.rev.succ := by
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_rev,i]
      omega
    have positive := sperm.coordinate point onGrid i coordinate
    have slot : weights.length-label.val = i.val := by simp only [width,i]
    have inside : i.val < weights.length := i.isLt.trans_eq width.symm
    have entry : weights[i.val]?.getD 0 = (weight point i).toNat := by
      rw [List.getElem?_eq_getElem inside,Option.getD_some]
      exact List.getElem_ofFn _
    simp only [KuhnSperner.supports,beq_eq_false_iff_ne.mpr zero,Bool.false_eq_true,↓reduceIte,slot,entry,
      Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨by omega,by omega⟩

theorem spernerInstance_valid (x : Instance) (valid : x.valid = true) (dimension : 0 < x.circuit.inputs.length) :
    (spernerInstance x).valid = true := by
  let w := List.replicate (labelAxes x).length false
  obtain ⟨cValid,cWidth,_⟩ := labelCircuit_correct x w (List.length_replicate ..)
  have axes : x.circuit.inputs.isEmpty = false := by
    apply Bool.eq_false_of_not_eq_true
    intro empty
    exact Nat.ne_of_gt dimension (List.isEmpty_iff_length_eq_zero.mp empty)
  have size : (labelCircuit x).inputWidth = x.circuit.inputs.length*(gridShape x).slots.length :=
    cWidth.trans (labelAxes_length x)
  simp only [KuhnSperner.Instance.valid,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq]
  exact ⟨⟨⟨by change (!x.circuit.inputs.isEmpty) = true; rw [axes]; rfl, side_pos x valid dimension⟩, cValid⟩,size⟩

theorem spernerInstance_color (x : Instance) (valid : x.valid = true) (dimension : 0 < x.circuit.inputs.length)
    (point : Fin x.circuit.inputs.length → Int) (onGrid : InOrderedSimplex x.gridSide point) :
    (spernerInstance x).pointColor (side_pos x valid dimension) point = gridColor x.circuit x.mesh point := by
  let weights := KuhnSperner.pointWeights point
  let w := writeSlots ((gridShape x).slots,weights)
  have width : w.length = (labelAxes x).length := by
    rw [show w = writeSlots ((gridShape x).slots,weights) from rfl,writeSlots_eq,encodeSlots_length,labelAxes_length]
    rw [show weights.length = x.circuit.inputs.length from List.length_ofFn ..]
  apply Fin.ext
  change KuhnSperner.boundaryColor (weights,x.gridSide,readSlot ((labelCircuit x).eval w)) = _
  rw [(labelCircuit_correct x w width).2.2,labelQuery_correct x valid point onGrid]
  exact ite_eq_left (gridColor_supported x valid dimension point onGrid)

private theorem fullCell (x : Instance) (valid : x.valid = true) (dimension : 0 < x.circuit.inputs.length)
    (key : GridKey) (accepted : KuhnSperner.IsSolution (spernerInstance x) (.panchromatic key)) :
    ∃ cell : GridCell x.circuit.inputs.length x.gridSide, cell.key = key ∧
      cell.dimension = x.circuit.inputs.length ∧ Function.Surjective (kuhnColor x.circuit x.mesh cell.simplex) := by
  let y := spernerInstance x
  have positive : 0 < y.side := side_pos x valid dimension
  simp only [KuhnSperner.IsSolution,KuhnSperner.check,KuhnSperner.simplexCheck,Bool.and_eq_true_iff,
    decide_eq_true_eq,beq_iff_eq] at accepted
  have decoded := (GridKey.check_spec key y.axes.length y.side).mp accepted.2.1.2
  cases found : key.decode y.axes.length y.side with
  | none => rw [found] at decoded; contradiction
  | some cell =>
    have same := GridKey.key_of_decode key cell found
    have originWidth : key.origin.length = y.axes.length := accepted.2.1.1
    have top : cell.dimension = y.axes.length := by
      calc
        _ = cell.key.origin.length := (List.length_ofFn ..).symm
        _ = y.axes.length := same ▸ originWidth
    refine ⟨cell,same,top,?_⟩
    intro label
    have present : label.val ∈ List.range (y.axes.length+1) := List.mem_range.mpr (by rw [← top]; exact label.isLt)
    have occurs := List.contains_iff_mem.mp (List.all_eq_true.mp accepted.2.2 _ present)
    rw [← same,KuhnSperner.simplexColors_spec y positive cell top] at occurs
    obtain ⟨i, named⟩ := List.mem_ofFn.mp occurs
    refine ⟨i, Fin.ext ?_⟩
    rcases cell with ⟨n,bound,simplex,domain⟩
    change n = x.circuit.inputs.length at top
    subst n
    have topColor : (y.colorFamily positive).color y.axes.length bound = y.pointColor positive :=
      ColorFamily.fromColor_top ..
    change ((y.colorFamily positive).color y.axes.length bound (simplex.vertex i)).val = label.val at named
    rw [topColor,spernerInstance_color x valid dimension _ ((simplex.inChamber_iff _).mp domain i)] at named
    exact named

private theorem recover_correct (x : Instance) (a : KuhnSperner.Answer)
    (accepted : KuhnSperner.IsSolution (spernerInstance x) a) : IsSolution x (recover (x,a)) := by
  cases valid : x.valid with
  | false =>
    simp [recover,finishRecovery,prepareRecovery,IsSolution,check,valid]
  | true =>
    cases a with
    | invalidInstance =>
      by_cases dimension : 0 < x.circuit.inputs.length
      · simp [KuhnSperner.IsSolution,KuhnSperner.check,spernerInstance_valid x valid dimension] at accepted
      · exact recover_zero_dimensional x valid (Nat.eq_zero_of_not_pos dimension)
    | panchromatic key =>
      have dimension : 0 < x.circuit.inputs.length := by
        have h := accepted
        simp only [KuhnSperner.IsSolution,KuhnSperner.check,KuhnSperner.Instance.valid,Bool.and_eq_true_iff,
          decide_eq_true_eq,Bool.not_eq_true'] at h
        by_contra zero
        have empty : (spernerInstance x).axes.isEmpty = true := by
          apply List.isEmpty_iff_length_eq_zero.mpr
          change x.circuit.inputs.length = 0
          omega
        exact Bool.false_ne_true (h.1.1.1.1.1.symm.trans empty)
      obtain ⟨cell,rfl,top,full⟩ := fullCell x valid dimension key accepted
      exact recover_of_full x valid cell top full

private def recoveryFrame : PairInput Instance.binaryEncoding KuhnSperner.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (KuhnSperner.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

noncomputable def toKuhnSperner : Reduction problem KuhnSperner.problem :=
  Reduction.ofCompiled spernerInstance recover ⟨spernerInstanceCertificate⟩ recoveryFrame ⟨recoverCertificate⟩ recover_correct

end TFNP.Brouwer

namespace TFNP

noncomputable abbrev brouwerToKuhnSpernerReduction := Brouwer.toKuhnSperner

end TFNP
