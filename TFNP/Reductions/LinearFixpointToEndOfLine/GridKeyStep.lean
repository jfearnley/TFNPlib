import TFNP.Reductions.LinearFixpointToEndOfLine.GridKeyPartner
import TFNP.Reductions.LinearFixpointToEndOfLine.GridPortProgram

/-!
# The outgoing or incoming grid move from a list of labels

Geometric invariants justify the selected port and the generated
neighbor. A key rejected by the dimension or chamber test is kept
fixed.
-/

namespace TFNP.Kuhn

def chooseListPort (input : Nat × Bool × List Nat × List Nat) : Option (Option Nat) :=
  let (height,outgoing,order,labels) := input
  let ports := none :: (List.range (order.length+1)).map some
  ports.find? fun p => directionMatches outgoing (listPortScore (height,p,order,labels))

theorem chooseListPort_eq {height : Nat} {side : Int} (family : ColorFamily height side)
    (cell : GridCell height side) (outgoing : Bool) :
    chooseListPort (height,outgoing,cell.key.order,
      List.ofFn fun i => (cell.simplex.labels (family.color cell.dimension cell.bound) i).val) =
      (cell.directedPort family outgoing).map Port.listIndex := by
  let n := cell.dimension
  let color := family.color n cell.bound
  have indexList : (ports n).map Port.listIndex = none :: (List.range (n+1)).map some := by
    simp only [ports, List.map_cons, Port.listIndex, List.map_map]
    apply congrArg (List.cons none)
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [Function.comp_def, Port.listIndex]
  change ((none :: (List.range (cell.key.order.length+1)).map some).find? fun p =>
    directionMatches outgoing (listPortScore (height,p,cell.key.order,
      List.ofFn fun i => (cell.simplex.labels color i).val))) = _
  rw [show cell.key.order.length = n from List.length_ofFn]
  rw [← indexList, List.find?_map, GridCell.directedPort]
  congr 1
  congr 1
  funext p
  simp only [Function.comp_def, GridCell.key, GridPort.score, GridCell.ref]
  exact congrArg (directionMatches outgoing) (listPortScore_eq height cell.simplex color p)

def GridKey.stepFromLabels (input : GridKey × Nat × Nat × Bool × List Nat) : GridKey :=
  let (key,height,side,outgoing,labels) := input
  if GridKey.check (key,height,side) then
    match chooseListPort (height,outgoing,key.order,labels) with
    | none => key
    | some port => GridKey.partner (key,height,side,port)
  else key

theorem GridKey.stepFromLabels_invalid {height side : Nat} (key : GridKey) (outgoing : Bool)
    (labels : List Nat) (invalid : key.decode height side = none) :
    GridKey.stepFromLabels (key,height,side,outgoing,labels) = key := by
  have rejected : GridKey.check (key,height,side) ≠ true := by
    intro yes
    simpa [invalid] using (GridKey.check_spec key height side).mp yes
  simp [GridKey.stepFromLabels, rejected]

theorem GridCell.stepFromLabels_eq {height side : Nat} (family : ColorFamily height side)
    (sidePos : (0 : Int) < side) (cell : GridCell height side) (outgoing : Bool) :
    GridKey.stepFromLabels
      (cell.key,height,side,outgoing,
        List.ofFn fun i => (cell.simplex.labels (family.color cell.dimension cell.bound) i).val) =
      (cell.step family sidePos outgoing).key := by
  have checked : GridKey.check (cell.key,height,side) = true := by
    apply (GridKey.check_spec ..).mpr
    rw [cell.decode_key]
    rfl
  simp only [GridKey.stepFromLabels, checked, ↓reduceIte, chooseListPort_eq]
  cases chosen : cell.directedPort family outgoing with
  | none =>
    rw [cell.step_none family sidePos outgoing chosen]
    rfl
  | some p =>
    have active := directionMatches_nonzero ((cell.directedPort_eq_some family outgoing p).mp chosen)
    rw [cell.step_some family sidePos outgoing p chosen active]
    rcases cell with ⟨n,bound,s,inChamber⟩
    cases p with
    | up =>
      simp only [Option.map_some, Port.listIndex, GridKey.partner, GridCell.ref, GridPort.partnerRef]
      exact GridCell.key_lift _ _ _ sidePos
    | facet omitted =>
      cases n with
      | zero => exact False.elim (active rfl)
      | succ n =>
        exact GridKey.partner_facet_correct family s bound inChamber omitted
          ((GridCell.facetFacts family ⟨n+1,bound,s,inChamber⟩ omitted active).2)


ptime_compile chooseListPort as certifiedChooseListPort
ptime_compile GridKey.stepFromLabels as certifiedStepFromLabels

end TFNP.Kuhn
