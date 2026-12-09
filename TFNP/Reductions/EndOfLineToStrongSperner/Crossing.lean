import TFNP.Data.Circuit.Boolean

/-!
# A locally directed crossing replacement

A crossing of one horizontal track and one vertical track is replaced by
two disjoint quarter turns. Each incoming side joins the outgoing side of
the other track. The turns occupy opposite corners and preserve all four
boundary directions.

## References

Chen and Deng, §3 and Figure 2 of
[On the Complexity of 2D Discrete Fixed Point Problem](https://eccc.weizmann.ac.il/report/2006/037/download/).
-/

namespace TFNP.PlanarPath

/-- A side lies on a track and on one side of its crossing point. -/
structure Arm where
  vertical : Bool
  positive : Bool
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

inductive CrossingPoint where
  | arm (a : Arm)
  | corner (east north : Bool)
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

/-- Track directions give the side at which flow leaves the crossing. -/
structure Flow where
  eastward : Bool
  northward : Bool
  deriving DecidableEq, Repr, PTime.Encoding.BinaryEncoding

def Flow.isExit (flow : Flow) (a : Arm) : Bool :=
  a.positive == (if a.vertical then flow.northward else flow.eastward)

def armCorner (flow : Flow) (a : Arm) : CrossingPoint :=
  if a.vertical then .corner (if flow.isExit a then !flow.eastward else flow.eastward) a.positive
  else .corner a.positive (if flow.isExit a then !flow.northward else flow.northward)

def cornerArms (east north : Bool) : Arm × Arm :=
  (⟨false,east⟩,⟨true,north⟩)

def advance (flow : Flow) : CrossingPoint → Option CrossingPoint
  | .arm a => if flow.isExit a then none else some (armCorner flow a)
  | .corner east north =>
    let (h,v) := cornerArms east north
    if flow.isExit h then
      if flow.isExit v then none else some (.arm h)
    else if flow.isExit v then some (.arm v) else none

def retreat (flow : Flow) : CrossingPoint → Option CrossingPoint
  | .arm a => if flow.isExit a then some (armCorner flow a) else none
  | .corner east north =>
    let (h,v) := cornerArms east north
    if flow.isExit h then
      if flow.isExit v then none else some (.arm v)
    else if flow.isExit v then some (.arm h) else none

theorem advance_retreat (flow : Flow) (p q : CrossingPoint) :
    advance flow p = some q ↔ retreat flow q = some p := by
  rcases flow with ⟨h,v⟩
  rcases p with ⟨⟨a,b⟩⟩ | ⟨a,b⟩ <;> rcases q with ⟨⟨c,d⟩⟩ | ⟨c,d⟩ <;>
    cases h <;> cases v <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem turn_path (flow : Flow) (a : Arm) (incoming : flow.isExit a = false) :
    let out : Arm := ⟨!a.vertical, if a.vertical then flow.eastward else flow.northward⟩
    advance flow (.arm a) = some (armCorner flow a) ∧
      advance flow (armCorner flow a) = some (.arm out) ∧ flow.isExit out = true := by
  rcases flow with ⟨h,v⟩
  rcases a with ⟨ax,side⟩
  cases h <;> cases v <;> cases ax <;> cases side <;>
    simp_all [advance,armCorner,cornerArms,Flow.isExit]

end TFNP.PlanarPath
